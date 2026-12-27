r"""
Resolution
==========

Compute resolutions of singularities.

"""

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

from __future__ import annotations

from .AssociatedCenter.associated_center import AssociatedCenter
from .Weightings import WeightedSubscheme

from sage.schemes.generic.morphism import SchemeMorphism
from sage.schemes.generic.algebraic_scheme import AlgebraicScheme_subscheme

def Resolve(Y: AlgebraicScheme_subscheme) -> tuple[AlgebraicScheme_subscheme, SchemeMorphism]:
    r"""
    Compute (embedded) resolution of singularities of an algebraic scheme :math:`Y`, 
    using the algorithm of [ATW2024].

    It is defined by recurssion as follows. Given an embedding into an ambient smooth scheme :math:`Y\subset X`, define

    .. MATH ::

        & X^0 = (X, Y) \\
        \forall k\geq 0 \colon & (X^{k+1}, Y^{k+1}) = \mathrm{Bl}_{Z^k_\bullet}(X^k, Y^k)

    where :math:`Z^k_\bullet = Z_\bullet^{\mathrm{as}}(X^k,Y^k)` is the associated center of :math:`Y^k` in :math:`X^k`, as defined in [ATW2024]. 
    Then a resolution of :math:`Y` is given by :math:`Y^k` where :math:`k` is the smallest integer such that `Y^k` is smooth, along with the composition of blowdown maps: 

    .. MATH ::
        
        \sigma = \sigma_k \circ \cdots \circ \sigma_1 \colon (X^k, Y^k) \longrightarrow (X,Y).
    
    REFERENCES:

    .. [ATW2024] Abramovich, D., Temkin, M. and Włodarczyk, J.,
       *Functorial embedded resolution via weighted blowings up*,
       Algebra and Number Theory, Vol. 18, No. 8, pp. 1557-1587,
       2024. :doi:`10.2140/ant.2024.18.1557`
    """

    if Y.is_smooth():
        return Y, Y.identity_morphism()
    
    Z = AssociatedCenter(Y)
    BY = WeightedBlowup(Y,Z)

    return Resolve(BY)

def WeightedBlowup(Y: AlgebraicScheme_subscheme, Z: WeightedSubscheme) -> tuple[AlgebraicScheme_subscheme,SchemeMorphism] :

    raise NotImplementedError("Weighted blowups are not yet implemented")

