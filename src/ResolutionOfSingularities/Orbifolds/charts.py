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
Affine orbifold charts and their transition maps.
"""

from __future__ import annotations

from sage.all import *
from sage.structure.sage_object import SageObject

from .actions import FiniteGroupAction


class OrbifoldChart(SageObject):
    r"""
    An affine orbifold chart with coordinate labels and a finite group action.

    Charts are normally constructed through
    :meth:`OrbifoldScheme.chart`.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: B = OrbifoldScheme(2, QQ)
        sage: R.<s,t> = PolynomialRing(QQ)
        sage: G = SymmetricGroup(2)
        sage: action = FiniteGroupAction(G, R)
        sage: U = B.chart('s t', action=action)
        sage: U
        Orbifold chart 0 with coordinates ['s', 't']
        sage: U.coordinate_ring is R
        True
        sage: U.action.order
        2
        sage: U.affine_subscheme(R.ideal(s + t)).is_smooth()
        True
    """

    def __init__(self, orbifold, coordinate_ring, action, index=None):
        if not isinstance(action, FiniteGroupAction):
            raise TypeError("an orbifold chart requires a FiniteGroupAction")
        if action.domain() != coordinate_ring:
            raise ValueError(
                "the group action must act on the chart coordinate ring"
            )
        if not action.is_linear():
            raise ValueError("the group action must be linear")
        if not action.is_faithful():
            raise ValueError("the group action must be faithful")
        self._orbifold = orbifold
        self.coordinate_ring = coordinate_ring
        self.scheme = Spec(coordinate_ring)
        self.action = action
        self.index = index

    def _repr_(self):
        return (
            f"Orbifold chart {self.index} with coordinates "
            f"{list(self.coordinate_ring.variable_names())}"
        )

    def __getitem__(self, index):
        r"""Return the coordinate variable or tuple of variables of this chart."""
        return self.coordinate_ring.gens()[index]

    def _first_ngens(self, n):
        r"""Return the first ``n`` coordinate variables (used by the Sage preparser)."""
        if n != len(self.coordinate_ring.gens()):
            raise ValueError("the number of coordinate names must match the chart dimension")
        return self.coordinate_ring.gens()[:n]

    @property
    def coordinates(self):
        r"""Return the coordinate labels of this chart."""
        return tuple(self.coordinate_ring.variable_names())

    def transition_map(
        self,
        other,
        transformations,
        actions=None,
        localization_element=None,
    ):
        r"""
        Add and return the transition map between this chart and ``other``.

        ``transformations`` is either the pair of ring maps from the two
        chart coordinate rings to their common cover ring, or a list of
        coordinate expressions expressing the other chart coordinates in
        terms of this chart's coordinates.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: B = OrbifoldScheme(2, QQ)
            sage: R.<t,u> = PolynomialRing(QQ)
            sage: action = FiniteGroupAction(SymmetricGroup(2), R)
            sage: U0 = B.chart('t u', action=action)
            sage: U1 = B.chart('t u', action=action)
            sage: identity = R.hom(list(R.gens()), R)
            sage: O = U0.transition_map(U1, (identity, identity))
            sage: O.charts == (U0, U1)
            True
            sage: print(O.display())
            Chart 0 -> overlap:
              t = t
              u = u
            Chart 1 -> overlap:
              t = t
              u = u

        A coordinate change can also be described by expressions::

            sage: M = OrbifoldScheme(2, QQ)
            sage: X.<x,y> = M.chart()
            sage: Y.<u,v> = M.chart()
            sage: T = X.transition_map(Y, [x + y, x - y])
            sage: T
            Change of coordinates from Orbifold chart 0 with coordinates ['x', 'y'] to Orbifold chart 1 with coordinates ['u', 'v']
            sage: print(T.display())
            Chart 0 -> overlap:
              x = x
              y = y
            <BLANKLINE>
            Chart 1 -> overlap:
              u = x + y
              v = x - y
        """
        if not isinstance(other, OrbifoldChart):
            raise TypeError("other must be an OrbifoldChart")
        if other.index == self.index:
            raise ValueError("a transition requires two different charts")
        if other._orbifold is not self._orbifold:
            raise ValueError("both charts must belong to the same orbifold")
        transition = OrbifoldTransitionMap(
            self,
            other,
            transformations,
            actions=actions,
            localization_element=localization_element,
        )
        self._orbifold._register_transition(transition)
        return transition

    def affine_subscheme(self, I):
        r"""
        Return the affine subscheme defined by ``I`` in the chart coordinates,
        for affine smoothness and affine-only algorithms.
        """
        if hasattr(I, "defining_ideal"):
            I = I.defining_ideal()
        if not hasattr(self, "_affine_space"):
            names = self.coordinate_ring.variable_names()
            self._affine_space = AffineSpace(
                len(names),
                self.coordinate_ring.base_ring(),
                names=list(names),
            )
            ring = self._affine_space.coordinate_ring()
            self._affine_ring = ring
            self._to_affine_ring = self.coordinate_ring.hom(list(ring.gens()), ring)
        images = [self._to_affine_ring(g) for g in I.gens()]
        images = [g for g in images if not g.is_zero()]
        return self._affine_space.subscheme(images)


class OrbifoldTransitionMap(SageObject):
    r"""
    Transition datum between two affine orbifold charts.

    An overlap is a common cover of two charts together with maps to both
    charts and optional lifted finite-group actions.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: B = OrbifoldScheme(2, QQ)
        sage: R.<t,u> = PolynomialRing(QQ)
        sage: G = SymmetricGroup(2)
        sage: action = FiniteGroupAction(G, R)
        sage: U0 = B.chart('t u', action=action)
        sage: U1 = B.chart('t u', action=action)
        sage: identity = R.hom(list(R.gens()), R)
        sage: O = U0.transition_map(
        ....:     U1, (identity, identity), actions=(U0.action, U1.action))
        sage: O
        Change of coordinates from Orbifold chart 0 with coordinates ['t', 'u'] to Orbifold chart 1 with coordinates ['t', 'u']
        sage: type(O)
        <class 'ResolutionOfSingularities.Orbifolds.charts.OrbifoldTransitionMap'>
        sage: print(O.display())
        Chart 0 -> overlap:
          t = t
          u = u
        Chart 1 -> overlap:
          t = t
          u = u
        sage: O.coordinate_ring.ngens()
        2
        sage: len(O.gluing_maps())
        2
        sage: O.morphism_to_chart(0).domain() is O.scheme
        True
        sage: O.chart_action(0).order, O.chart_action(1).order
        (2, 2)
        sage: O.transition_ring_map(0, 1)(R.gen(0))
        t
        sage: O.pullback_ideal(0, R.ideal(R.gen(0))).is_zero()
        False
        sage: O.is_compatible(R.ideal(R.gen(0)), R.ideal(R.gen(0)))
        True
        sage: O.swapped().charts[0] is U1
        True
    """

    def __init__(
        self,
        chart_i,
        chart_j,
        transformations,
        actions=None,
        localization_element=None,
    ):
        self.charts = (chart_i, chart_j)
        self.actions = actions
        self._localization_element = localization_element
        if (
            isinstance(transformations, (list, tuple))
            and len(transformations) == 2
            and all(hasattr(t, "domain") and hasattr(t, "codomain") for t in transformations)
        ):
            ring_maps = tuple(transformations)
        else:
            expressions = (
                list(transformations)
                if isinstance(transformations, (list, tuple))
                else [transformations]
            )
            if len(expressions) != chart_j.coordinate_ring.ngens():
                raise ValueError(
                    "the number of transformation expressions must match the chart dimension"
                )
            cover_ring = chart_i.coordinate_ring
            identity = cover_ring.hom(list(cover_ring.gens()), cover_ring)
            ring_maps = (
                identity,
                chart_j.coordinate_ring.hom(list(expressions), cover_ring),
            )
        if ring_maps[0].domain() != chart_i.coordinate_ring:
            raise ValueError("the first map must start on the first chart ring")
        if ring_maps[1].domain() != chart_j.coordinate_ring:
            raise ValueError("the second map must start on the second chart ring")
        if ring_maps[0].codomain() != ring_maps[1].codomain():
            raise ValueError("both transition maps must have the same codomain")
        self.coordinate_ring = ring_maps[0].codomain()
        self.ring_maps = ring_maps
        self.scheme = Spec(self.coordinate_ring)
        self.morphisms = (
            self.scheme.hom(ring_maps[0], chart_i.scheme),
            self.scheme.hom(ring_maps[1], chart_j.scheme),
        )

    def _repr_(self):
        return (
            f"Change of coordinates from {self.charts[0]} "
            f"to {self.charts[1]}"
        )

    def display(self):
        r"""
        Display the coordinate maps from both charts into the common cover.
        """
        from sage.tensor.modules.format_utilities import FormattedExpansion

        text_lines = []
        latex_lines = [r"\left\{\begin{array}{lcl}"]
        for position, (chart, ring_map) in enumerate(
            zip(self.charts, self.ring_maps)
        ):
            if position:
                text_lines.append("")
            text_lines.append(f"Chart {chart.index} -> overlap:")
            for variable in chart.coordinate_ring.gens():
                image = ring_map(variable)
                text_lines.append(f"  {variable} = {image}")
                latex_lines.append(
                    f"{latex(variable)} & = & {latex(image)}\\"
                )
        latex_lines[-1] = latex_lines[-1][:-2] + r"\end{array}\right."
        return FormattedExpansion("\n".join(text_lines), "\n".join(latex_lines))

    disp = display

    def gluing_maps(self):
        r"""
        Return the two morphisms from the overlap cover to the two charts.
        """
        return self.morphisms

    def morphism_to_chart(self, position: int):
        r"""
        Return the morphism from the overlap to either chart.

        ``position = 0`` gives the first chart and ``position = 1`` the second.
        """
        return self.morphisms[position]

    def chart_action(self, position: int):
        r"""
        Return the lift of the action of one of the charts to the overlap cover.
        """
        if self.actions is None:
            raise NotImplementedError("no actions were recorded for this overlap")
        return self.actions[position]

    def transition_ring_map(self, from_position: int, to_position: int):
        r"""
        Return the coordinate ring map describing the transition between the
        two charts.

        The returned map goes from the coordinate ring of the chart at
        ``from_position`` to the overlap coordinate ring.
        """
        return self.ring_maps[from_position]

    def pullback_ideal(self, position: int, I):
        r"""
        Pull back an ideal or subscheme from one of the two charts into the
        overlap coordinate ring.
        """
        if hasattr(I, "defining_ideal"):
            I = I.defining_ideal()
        ring_map = self.ring_maps[position]
        return self.coordinate_ring.ideal([ring_map(g) for g in I.gens()])

    def _clear_denominators_ideal(self, I):
        """Turn a localization ideal into the corresponding saturated
        polynomial-ring ideal."""
        L = self.coordinate_ring
        base = L.base_ring()
        generators = []
        for g in I.gens():
            if g == 0:
                continue
            if hasattr(g, "numerator"):
                generators.append(g.numerator())
            else:
                generators.append(base(g))
        J = base.ideal(generators)
        if self._localization_element is not None and not J.is_zero():
            J = J.saturation(self._localization_element)[0]
        return J

    def is_compatible(self, I0, I1):
        r"""Return whether two chart ideals define the same subscheme on the overlap."""
        J0 = self.pullback_ideal(0, I0)
        J1 = self.pullback_ideal(1, I1)
        if self._localization_element is None:
            return J0 == J1
        return self._clear_denominators_ideal(J0) == self._clear_denominators_ideal(J1)

    def swapped(self):
        r"""
        Return the same overlap with the roles of the two charts exchanged.
        """
        actions = None
        if self.actions is not None:
            actions = (self.actions[1], self.actions[0])
        return OrbifoldTransitionMap(
            self.charts[1],
            self.charts[0],
            (self.ring_maps[1], self.ring_maps[0]),
            actions=actions,
            localization_element=self._localization_element,
        )
