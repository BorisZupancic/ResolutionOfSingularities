# Copyright (C) 2026 Boris Zupancic <boris.zupancic@mail.mcgill.ca>
#
# This program is free software: you can redistribute it and/or modify
# it under the terms of the GNU General Public License as published by
# the Free Software Foundation, either version 3 of the License, or
# (at your option) any later version.
#
# This program is distributed in the hope that it will be useful,
# but WITHOUT ANY WARRANTY; without even the implied warranty of
# MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
# GNU General Public License for more details.
#
# You should have received a copy of the GNU General Public License
# along with this program.  If not, see <https://www.gnu.org/licenses/>.

r"""
Orbifold schemes assembled from affine orbifold charts.
"""

from __future__ import annotations

from sage.all import *
from sage.schemes.generic.scheme import Scheme

from .actions import FiniteGroupAction
from .charts import OrbifoldChart, OrbifoldTransitionMap


class OrbifoldScheme(Scheme):
    r"""
    An orbifold of a given dimension over a base ring.

    Charts are added one at a time with :meth:`chart`, and their
    transitions with :meth:`OrbifoldChart.transition_map`.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: B = OrbifoldScheme(2, QQ)
        sage: B.dimension(), B.base_ring()
        (2, Rational Field)
        sage: C = OrbifoldScheme(2, QQ)
        sage: X.<x,y> = C.chart('x y')
        sage: Y.<u,v> = C.chart()
        sage: Y.coordinates, u, v
        (('u', 'v'), u, v)
        sage: R.<t,u> = PolynomialRing(QQ)
        sage: G = SymmetricGroup(2)
        sage: action = FiniteGroupAction(G, R)
        sage: U0 = B.chart('t u', action=action)
        sage: U1 = B.chart('t u', action=action)
        sage: U0, U1
        (Orbifold chart 0 with coordinates ['t', 'u'],
         Orbifold chart 1 with coordinates ['t', 'u'])
        sage: identity = R.hom(list(R.gens()), R)
        sage: T = U0.transition_map(U1, (identity, identity))
        sage: T
        Change of coordinates from Orbifold chart 0 with coordinates ['t', 'u'] to Orbifold chart 1 with coordinates ['t', 'u']
        sage: B.ncharts()
        2
        sage: B[0] is U0
        True
        sage: B.transition(0, 1).charts == (U0, U1)
        True
        sage: sorted(B.transitions)
        [(0, 1)]
    """

    def __init__(self, dimension, base_ring):
        self._dimension = ZZ(dimension)
        self._base_ring = base_ring
        self._charts = []
        self._charts_by_index = {}
        self._local_schemes = {}
        self._charted = False
        self.transitions = {}

    def is_charted(self):
        r"""Return whether this orbifold is stored over several ambient charts."""
        return self._charted

    def _repr_(self):
        ambient = getattr(self, "ambient", None)
        if self._charted:
            if ambient is not None:
                return (
                    f"Orbifold scheme over {ambient} "
                    f"described in ambient charts {tuple(self._local_schemes)}"
                )
            return f"Orbifold scheme with local charts {tuple(self._local_schemes)}"
        if ambient is not None:
            return (
                f"Orbifold scheme with {len(self._charts)} chart(s) over {ambient}"
            )
        return (
            f"Orbifold scheme of dimension {self._dimension} over "
            f"{self._base_ring} with {len(self._charts)} chart(s)"
        )

    def dimension(self):
        r"""Return the dimension of the orbifold."""
        return self._dimension

    def base_ring(self):
        r"""Return the base ring of the orbifold."""
        return self._base_ring

    def ncharts(self):
        r"""Return the number of charts in the construction."""
        if self._charted:
            return len(self._local_schemes)
        return len(self._charts)

    @property
    def charts(self):
        r"""Return the charts, or the local orbifolds in the charted case."""
        if self._charted:
            return dict(self._local_schemes)
        return tuple(self._charts)

    def chart(self, coordinates="", names=None, action=None, key=None):
        r"""
        Construct a chart with the given coordinate labels and finite group action.

        The syntax mirrors Sage manifolds: ``U = B.chart('x y')`` or
        ``U.<x,y> = B.chart()``. If ``action`` is omitted, the trivial action
        is used.
        """
        if self._charted:
            raise ValueError("cannot add individual charts to a charted orbifold")
        if isinstance(coordinates, str):
            labels = coordinates.split()
        elif coordinates:
            labels = list(coordinates)
        else:
            labels = []
        if not labels and names is not None:
            labels = list(names)
        if not labels:
            raise ValueError("coordinate labels must be provided")
        if len(labels) != self._dimension:
            raise ValueError(
                "the number of coordinates must match the orbifold dimension"
            )
        coordinate_ring = PolynomialRing(self._base_ring, labels)
        if action is None:
            trivial_group = CyclicPermutationGroup(1)
            action = FiniteGroupAction(
                trivial_group, coordinate_ring, lambda g, element: element
            )
        if not isinstance(action, FiniteGroupAction):
            raise TypeError("action must be a FiniteGroupAction")
        if action.domain() != coordinate_ring:
            domain = action.domain()
            if (
                hasattr(domain, "variable_names")
                and tuple(domain.variable_names()) == tuple(coordinate_ring.variable_names())
                and domain.base_ring() == coordinate_ring.base_ring()
            ):
                action = FiniteGroupAction(
                    action.actor(), coordinate_ring, action.op
                )
            else:
                raise ValueError(
                    "the action must act on the coordinate ring of the chart"
                )
        if key is None:
            key = len(self._charts)
        if key in self._charts_by_index:
            raise ValueError(f"a chart with key {key!r} already exists")
        chart = OrbifoldChart(self, coordinate_ring, action, index=key)
        self._charts.append(chart)
        self._charts_by_index[key] = chart
        return chart

    def add_local_scheme(self, key, local_scheme):
        r"""Add a local orbifold over an ambient chart, making this scheme charted."""
        if self._charts:
            raise ValueError("cannot mix local schemes with individual charts")
        self._charted = True
        self._local_schemes[key] = local_scheme
        return local_scheme

    def _register_transition(self, transition):
        chart_i, chart_j = transition.charts
        if not isinstance(transition, OrbifoldTransitionMap):
            raise TypeError("expected an OrbifoldTransitionMap")
        if chart_i._orbifold is not self or chart_j._orbifold is not self:
            raise ValueError("both charts must belong to this orbifold")
        self.transitions[(chart_i.index, chart_j.index)] = transition
        return transition

    def __getitem__(self, index):
        r"""
        Return a chart of the orbifold by key.

        For an affine orbifold this is a :class:`OrbifoldChart`.
        For a charted orbifold it is the local :class:`OrbifoldScheme`
        over the corresponding ambient chart.
        """
        if self._charted:
            return self._local_schemes[index]
        return self._charts_by_index[index]

    def smooth_charts(self):
        r"""
        Return all smooth affine charts, keyed by chart index or by
        ``(ambient_chart, local_chart)``.
        """
        if not self._charted:
            return {chart.index: chart for chart in self._charts}
        result = {}
        for outer_key, local_orbifold in self._local_schemes.items():
            for inner_key, chart in local_orbifold.smooth_charts().items():
                result[(outer_key, inner_key)] = chart
        return result

    def smooth_chart(self, key):
        r"""Return the smooth chart object for the given key."""
        if not self._charted:
            return self._charts_by_index[key]
        outer_key, inner_key = key
        return self._local_schemes[outer_key].smooth_chart(inner_key)

    def transition(self, i: int, j: int) -> OrbifoldTransitionMap:
        r"""Return the transition map between charts ``i`` and ``j``."""
        if self._charted:
            raise NotImplementedError(
                "cross-chart transitions of orbifolds are not yet implemented"
            )
        if i == j:
            raise ValueError("a transition requires two different charts")
        if (i, j) in self.transitions:
            return self.transitions[(i, j)]
        if (j, i) in self.transitions:
            return self.transitions[(j, i)].swapped()
        raise ValueError(f"no transition defined between charts {i!r} and {j!r}")
