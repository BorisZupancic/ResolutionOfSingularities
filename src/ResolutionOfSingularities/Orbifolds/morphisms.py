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
Morphisms between orbifolds.
"""

from __future__ import annotations

from sage.all import *
from sage.structure.sage_object import SageObject


class OrbifoldMorphism(SageObject):
    r"""
    A morphism between orbifolds.

    A morphism records its domain, codomain, and the scheme morphisms on
    affine charts of the domain.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *
        sage: B = OrbifoldScheme(2, QQ)
        sage: U = B.chart('x y')
        sage: phi = OrbifoldMorphism.identity(B)
        sage: phi.domain() is B and phi.codomain() is B
        True
        sage: phi
        Orbifold morphism from Orbifold scheme of dimension 2 over Rational Field with 1 chart(s) to Orbifold scheme of dimension 2 over Rational Field with 1 chart(s)
        sage: 0 in phi.chart_maps
        True
    """

    def __init__(
        self,
        domain,
        codomain,
        chart_maps=None,
        proper=False,
        surjective=False,
        isomorphism_outside_singular_locus=False,
    ):
        self._domain = domain
        self._codomain = codomain
        if chart_maps is None:
            chart_maps = {}
            if hasattr(domain, "smooth_charts"):
                for key, chart in domain.smooth_charts().items():
                    morphism = getattr(chart, "morphism", None)
                    if morphism is not None:
                        chart_maps[key] = morphism
        self.chart_maps = dict(chart_maps)
        self._proper = bool(proper)
        self._surjective = bool(surjective)
        self._isomorphism_outside_singular_locus = bool(
            isomorphism_outside_singular_locus
        )

    @classmethod
    def identity(cls, orbifold):
        r"""
        Return the identity morphism of ``orbifold``.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: B = OrbifoldScheme(1, QQ)
            sage: B.chart('x')
            Orbifold chart 0 with coordinates ['x']
            sage: OrbifoldMorphism.identity(B).domain() is B
            True
        """
        chart_maps = {}
        if hasattr(orbifold, "smooth_charts"):
            for key, chart in orbifold.smooth_charts().items():
                ring = chart.coordinate_ring
                identity = ring.hom(list(ring.gens()), ring)
                chart_maps[key] = chart.scheme.hom(identity, chart.scheme)
        return cls(
            orbifold,
            orbifold,
            chart_maps=chart_maps,
            proper=True,
            surjective=True,
            isomorphism_outside_singular_locus=True,
        )

    def domain(self):
        r"""Return the domain of the morphism."""
        return self._domain

    def codomain(self):
        r"""Return the codomain of the morphism."""
        return self._codomain

    def chart_map(self, key):
        r"""Return the scheme morphism on the chart with key ``key``."""
        return self.chart_maps[key]

    def is_identity(self):
        r"""Return whether this morphism records the identity."""
        return self._domain is self._codomain

    def is_proper(self):
        r"""Return whether this morphism is recorded as proper."""
        return self._proper

    def is_surjective(self):
        r"""Return whether this morphism is recorded as surjective."""
        return self._surjective

    def is_isomorphism_outside_singular_locus(self):
        r"""
        Return whether this morphism is recorded as an isomorphism outside
        the singular locus.
        """
        return self._isomorphism_outside_singular_locus

    def _repr_(self):
        return (
            f"Orbifold morphism from {self._domain} to {self._codomain}"
        )
