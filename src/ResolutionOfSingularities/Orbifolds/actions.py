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
Finite group actions on chart coordinate rings.
"""

from __future__ import annotations

from sage.all import *
from sage.categories.action import Action


class FiniteGroupAction(Action):
    r"""
    An action of a finite group on a ring.

    INPUT:

    - ``group`` -- a Sage ``FiniteGroup``.
    - ``ring`` -- the ring on which the group acts.
    - ``operation`` -- a callable ``(g, element) -> element``. If omitted,
      the built-in right multiplication ``element * g`` is used, which is
      the natural permutation action on a polynomial ring.

    The action is inherited from Sage's :class:`sage.categories.action.Action`;
    use ``act(g, element)`` to apply a group element.

    EXAMPLES::

        sage: from ResolutionOfSingularities.Orbifolds.actions import FiniteGroupAction
        sage: R.<x,y> = PolynomialRing(QQ)
        sage: G = SymmetricGroup(2)
        sage: action = FiniteGroupAction(G, R)
        sage: action.order
        2
        sage: action.is_trivial()
        False
        sage: action.act(G((1, 2)), x + 2*y)
        2*x + y
        sage: action.is_invariant(x + y)
        True
        sage: action.is_invariant(x - y)
        False
        sage: len(action.orbit(x + 2*y))
        2
        sage: action.is_linear()
        True
        sage: action.is_faithful()
        True
    """

    def __init__(self, group, ring, operation=None):
        if not hasattr(group, "is_finite") or not group.is_finite():
            raise ValueError("group must be a finite group")
        if operation is None:
            operation = lambda g, element: element * g
        if not callable(operation):
            raise TypeError("operation must be callable")
        Action.__init__(self, group, ring, is_left=True, op=operation)

    def _act_(self, g, element):
        return self.op(g, element)

    @property
    def order(self):
        r"""Return the order of the acting group."""
        return self.actor().order()

    def _repr_(self):
        return f"{self.actor()} acting on {self.domain()}"

    def is_trivial(self):
        r"""Return whether the acting group is trivial."""
        return self.order == 1

    def is_linear(self):
        r"""
        Return whether the action acts linearly on the polynomial variables.

        EXAMPLES::

            sage: from ResolutionOfSingularities.Orbifolds.actions import FiniteGroupAction
            sage: R.<x,y> = PolynomialRing(QQ)
            sage: G = SymmetricGroup(2)
            sage: FiniteGroupAction(G, R).is_linear()
            True
        """
        ring = self.domain()
        if not hasattr(ring, "gens"):
            return False
        for g in self.actor().gens():
            for variable in ring.gens():
                image = self.act(g, variable)
                if not image.is_zero():
                    degree = (
                        image.total_degree()
                        if hasattr(image, "total_degree")
                        else image.degree()
                    )
                    if not image.is_homogeneous() or degree != 1:
                        return False
        return True

    def is_invariant(self, element):
        r"""
        Return whether an element or ideal is fixed by the whole group action.

        EXAMPLES::

            sage: from ResolutionOfSingularities.Orbifolds.actions import FiniteGroupAction
            sage: R.<t,u> = PolynomialRing(QQ)
            sage: action = FiniteGroupAction(SymmetricGroup(2), R)
            sage: action.is_invariant(t + u)
            True
            sage: action.is_invariant(t - u)
            False
        """
        if (
            hasattr(element, "gens")
            and not hasattr(element, "dict")
            and not hasattr(element, "numerator")
        ):
            return all(self.is_invariant(h) for h in element.gens())
        if self.is_trivial():
            return True
        return all(
            self.act(g, element) == element for g in self.actor().gens()
        )

    def orbit(self, element):
        r"""
        Return the orbit of an element under the finite group action.

        EXAMPLES::

            sage: from ResolutionOfSingularities.Orbifolds.actions import FiniteGroupAction
            sage: R.<t,u> = PolynomialRing(QQ)
            sage: action = FiniteGroupAction(SymmetricGroup(2), R)
            sage: len(action.orbit(t + 2*u))
            2
        """
        return [self.act(g, element) for g in self.actor()]

    def is_faithful(self):
        r"""
        Return whether the action on the variables is faithful.

        EXAMPLES::

            sage: from ResolutionOfSingularities.Orbifolds.actions import FiniteGroupAction
            sage: R.<x,y> = PolynomialRing(QQ)
            sage: G = SymmetricGroup(2)
            sage: FiniteGroupAction(G, R).is_faithful()
            True
        """
        if self.is_trivial():
            return True
        ring = self.domain()
        if not hasattr(ring, "gens"):
            raise NotImplementedError("cannot test faithfulness on this action")
        variables = ring.gens()
        for g in self.actor():
            if g == self.actor().one():
                continue
            if all(self.act(g, variable) == variable for variable in variables):
                return False
        return True

