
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
Orbifold subschemes on orbifold covers.
"""

from __future__ import annotations

from sage.all import *
from sage.structure.sage_object import SageObject


class OrbifoldSubscheme(SageObject):
    r"""
    Closed subscheme on a charted orbifold, given by chart-wise ideals.

    INPUT:

    - ``ambient`` -- an :class:`OrbifoldScheme` or other charted ambient.
    - ``ideals`` -- dictionary mapping chart keys to ideals in chart rings.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: B = OrbifoldScheme(2, QQ)
        sage: R.<s,t> = PolynomialRing(QQ)
        sage: G = SymmetricGroup(2)
        sage: action = FiniteGroupAction(G, R)
        sage: U = B.chart('s t', action=action)
        sage: W = OrbifoldSubscheme(B, {0: R.ideal(s + t)})
        sage: W.is_charted()
        True
        sage: W.ambient_space() is B
        True
        sage: W.ncharts()
        1
        sage: W.ideal(0)
        Ideal (s + t) of Multivariate Polynomial Ring in s, t over Rational Field
        sage: W[0].is_smooth()
        True
        sage: W.chart(0).is_smooth()
        True
        sage: sorted(W.charts)
        [0]
        sage: sorted(W.affine_charts())
        [0]
        sage: W.is_smooth()
        True
        sage: W.is_equivariant()
        True
        sage: W.overlap_compatibility()
        True
    """

    def __init__(self, ambient, ideals):
        if not isinstance(ideals, dict) or not ideals:
            raise TypeError("ideals must be a non-empty dictionary keyed by chart")
        self.ambient = ambient
        self._ideals = dict(ideals)
        self._affine_subschemes = {}

    def _repr_(self):
        return (
            f"Orbifold subscheme of {self.ambient} "
            f"described in {len(self._ideals)} chart(s)"
        )


    def is_charted(self):
        r"""Return ``True``; the subscheme is stored chart-wise."""
        return True



    def ambient_space(self):
        r"""Return the ambient orbifold scheme."""
        return self.ambient



    def ncharts(self):
        r"""Return the number of charts."""
        return len(self._ideals)



    def ideal(self, key):
        r"""Return the defining ideal on chart ``key``."""
        return self._ideals[key]


    def __getitem__(self, key):
        return self.chart(key)


    def chart(self, key):
        r"""Return the affine subscheme on chart ``key``."""
        if key not in self._affine_subschemes:
            orbifold_chart = self.ambient.smooth_chart(key)
            self._affine_subschemes[key] = orbifold_chart.affine_subscheme(
                self._ideals[key]
            )
        return self._affine_subschemes[key]


    @property
    def charts(self):
        r"""Return a dictionary of chart-wise affine subschemes."""
        return {key: self.chart(key) for key in self._ideals}


    def affine_charts(self):
        r"""Return chart-wise affine subschemes for affine-only algorithms."""
        return self.charts



    def is_smooth(self):
        r"""
        Return whether every chart subscheme is smooth; empty and full charts
        are treated as smooth.
        """
        for key, ideal in self._ideals.items():
            if ideal.is_zero() or ideal.is_one():
                continue
            if not self.chart(key).is_smooth():
                return False
        return True



    def is_equivariant(self):
        r"""Return whether every local ideal is invariant under its chart action."""
        charts = self.ambient.smooth_charts()
        return all(
            charts[key].action.is_invariant(self._ideals[key])
            for key in self._ideals
        )



    def overlap_compatibility(self):
        r"""Return whether the chart ideals agree on all implemented overlaps."""
        charts = self.ambient.smooth_charts()
        if not self.ambient.is_charted():
            keys = sorted(charts)
            for a in range(len(keys)):
                for b in range(a + 1, len(keys)):
                    i, j = keys[a], keys[b]
                    transition = self.ambient.transition(i, j)
                    if not transition.is_compatible(
                        self._ideals[i], self._ideals[j]
                    ):
                        return False
            return True

        for outer_key, local_ambient in self.ambient.charts.items():
            local_keys = [
                inner_key
                for (outer, inner_key) in self._ideals
                if outer == outer_key
            ]
            for a in range(len(local_keys)):
                for b in range(a + 1, len(local_keys)):
                    i, j = local_keys[a], local_keys[b]
                    transition = local_ambient.transition(i, j)
                    if not transition.is_compatible(
                        self._ideals[(outer_key, i)],
                        self._ideals[(outer_key, j)],
                    ):
                        return False
        return True




