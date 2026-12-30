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

from sage.structure.sage_object import SageObject

from ..associated_center.associated_center import AssociatedCenter
from ..weighted.blowup import WeightedBlowup
from ..weighted.weightings import WeightedSubscheme

from sage.schemes.generic.morphism import SchemeMorphism
from sage.schemes.generic.algebraic_scheme import AlgebraicScheme_subscheme


class ChartedMorphism(SageObject):
    r"""
    Morphism recorded by a sequence of charted weighted blow-ups.

    Stores the source, target, and blow-up steps; local chart maps live on the
    blow-up schemes.
    """

    def __init__(self, domain, codomain, steps=(), inner=None):
        self._domain = domain
        self._codomain = codomain
        self._steps = tuple(steps)
        self._inner = inner

    def domain(self):
        r"""Return the source of the morphism."""
        return self._domain

    def codomain(self):
        r"""Return the target of the morphism."""
        return self._codomain

    def steps(self):
        r"""Return the recorded ``(blowup, center)`` steps."""
        return self._steps

    def _repr_(self):
        return (
            f"Charted resolution morphism from {self._domain} "
            f"to {self._codomain} ({len(self._steps)} blow-up step(s))"
        )


def _identity_resolution_morphism(Y):
    """Return the identity resolution morphism on ``Y``."""
    if isinstance(Y, AlgebraicScheme_subscheme) and hasattr(Y, "identity_morphism"):
        return Y.identity_morphism()
    return ChartedMorphism(Y, Y)


def _resolve(Y, max_steps):
    """Recursive implementation of :func:`Resolve`."""
    if Y.is_smooth():
        return Y, _identity_resolution_morphism(Y)
    if max_steps <= 0:
        raise RuntimeError("resolution did not terminate within max_steps")

    Z = AssociatedCenter(Y)
    B = WeightedBlowup(Y, Z)
    Y_next = B.strict_transform(Y)

    Y_resolved, sigma_rest = _resolve(Y_next, max_steps - 1)

    if isinstance(sigma_rest, ChartedMorphism):
        steps = sigma_rest._steps + ((B, Z),)
        inner = sigma_rest._inner
    else:
        steps = ((B, Z),)
        inner = sigma_rest
    sigma = ChartedMorphism(Y_resolved, Y, steps=steps, inner=inner)
    return Y_resolved, sigma


def Resolve(Y, max_steps: int = 20):
    r"""
    Compute an embedded resolution by recursively blowing up along the
    associated center and taking strict transforms, as in [ATW2024].

    INPUT:

    - ``Y`` -- an algebraic subscheme or a charted subscheme.
    - ``max_steps`` -- maximum number of weighted blow-up steps.

    OUTPUT:

    - a pair ``(Y_resolved, sigma)`` where ``Y_resolved`` is smooth and
      ``sigma`` is the morphism (or charted morphism) recording the blow-down
      steps.

    EXAMPLES::

        sage: from ResolutionOfSingularities import *

    Smooth input is returned with its identity morphism::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(y^2 - x)
        sage: Yr, sigma = Resolve(Y)
        sage: Yr.is_smooth()
        True
        sage: sigma.domain() == Y and sigma.codomain() == Y
        True

    The cusp resolves after one weighted blow-up::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x^2 + y^3)
        sage: Yr, sigma = Resolve(Y)
        sage: print(Yr)
        Charted subscheme of Weighted blow-up scheme with 2 chart(s) over Affine Space of dimension 2 over Rational Field described in 2 chart(s)
        sage: print(sigma)
        Charted resolution morphism from Charted subscheme of Weighted blow-up scheme with 2 chart(s) over Affine Space of dimension 2 over Rational Field described in 2 chart(s) to Closed subscheme of Affine Space of dimension 2 over Rational Field defined by:
          y^3 + x^2 (1 blow-up step(s))
        sage: Yr.is_smooth()
        True

    Starting cusp and its strict transform on chart 0:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**3)
        p = implicit_plot(Y.defining_ideal().gens()[0],
                          (x, -2, 2), (y, -2, 2), axes_labels=['x', 'y'])
        sphinx_plot(p)

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**3)
        Yr, _ = Resolve(Y)
        chart = Yr.ambient.smooth_chart(0)
        t, u1 = chart.coordinate_ring.gens()
        f = Yr.ideal(0).gens()[0]
        p = implicit_plot(f, (t, -2, 2), (u1, -2, 2),
                          axes_labels=['t', 'u1'])
        sphinx_plot(p)

    The node resolves after one weighted blow-up::

        sage: X.<x,y> = AffineSpace(QQ, 2)
        sage: Y = X.subscheme(x*y)
        sage: Yr, sigma = Resolve(Y)
        sage: print(Yr)
        Charted subscheme of Weighted blow-up scheme with 2 chart(s) over Affine Space of dimension 2 over Rational Field described in 2 chart(s)
        sage: print(sigma)
        Charted resolution morphism from Charted subscheme of Weighted blow-up scheme with 2 chart(s) over Affine Space of dimension 2 over Rational Field described in 2 chart(s) to Closed subscheme of Affine Space of dimension 2 over Rational Field defined by:
          x*y (1 blow-up step(s))
        sage: Yr.is_smooth()
        True

    Starting node and its strict transform on chart 0:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x*y)
        p = implicit_plot(Y.defining_ideal().gens()[0],
                          (x, -2, 2), (y, -2, 2), axes_labels=['x', 'y'])
        sphinx_plot(p)

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 2, names=['x', 'y'])
        x, y = X.coordinate_ring().gens()
        Y = X.subscheme(x*y)
        Yr, _ = Resolve(Y)
        chart = Yr.ambient.smooth_chart(0)
        t, u1 = chart.coordinate_ring.gens()
        f = Yr.ideal(0).gens()[0]
        p = implicit_plot(f, (t, -2, 2), (u1, -2, 2),
                          axes_labels=['t', 'u1'])
        sphinx_plot(p)

    The Whitney umbrella resolves after two weighted blow-ups::

        sage: X.<x,y,z> = AffineSpace(QQ, 3)
        sage: Y = X.subscheme(x^2 + y^2*z)
        sage: Yr, sigma = Resolve(Y)
        sage: print(Yr)
        Charted subscheme of Weighted blow-up scheme of Weighted subscheme of Weighted blow-up scheme with 3 chart(s) over Affine Space of dimension 3 over Rational Field described in charts (0, 1, 2) described in ambient charts (0, 1, 2) described in 4 chart(s)
        sage: print(sigma)
        Charted resolution morphism from Charted subscheme of Weighted blow-up scheme of Weighted subscheme of Weighted blow-up scheme with 3 chart(s) over Affine Space of dimension 3 over Rational Field described in charts (0, 1, 2) described in ambient charts (0, 1, 2) described in 4 chart(s) to Closed subscheme of Affine Space of dimension 3 over Rational Field defined by:
          y^2*z + x^2 (2 blow-up step(s))
        sage: Yr.is_smooth()
        True

    Starting Whitney umbrella and its strict transform on chart ``(1, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        p = implicit_plot3d(SR(Y.defining_ideal().gens()[0]),
                            (x, -1, 1), (y, -1, 1), (z, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    .. PLOT::

        from ResolutionOfSingularities import *
        X = AffineSpace(QQ, 3, names=['x', 'y', 'z'])
        x, y, z = X.coordinate_ring().gens()
        Y = X.subscheme(x**2 + y**2*z)
        Yr, _ = Resolve(Y)
        key = (1, 0)
        chart = Yr.ambient.smooth_chart(key)
        t, u0, u2 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot3d(SR(f), (t, -1, 1), (u0, -1, 1), (u2, -1, 1),
                            plot_points=35)
        sphinx_plot(p)

    A singular projective curve is resolved chart by chart::

        sage: P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        sage: u, v, w = P.coordinate_ring().gens()
        sage: Y = P.subscheme(u^2*w - v^3)
        sage: Yr, sigma = Resolve(Y)
        sage: print(Yr)
        Charted subscheme of Weighted blow-up scheme of Weighted subscheme of Projective Space of dimension 2 over Rational Field described in charts (0, 1, 2) described in ambient charts (0, 1, 2) described in 4 chart(s)
        sage: print(sigma)
        Charted resolution morphism from Charted subscheme of Weighted blow-up scheme of Weighted subscheme of Projective Space of dimension 2 over Rational Field described in charts (0, 1, 2) described in ambient charts (0, 1, 2) described in 4 chart(s) to Closed subscheme of Projective Space of dimension 2 over Rational Field defined by:
          -v^3 + u^2*w (1 blow-up step(s))
        sage: Yr.is_smooth()
        True

    Starting projective cusp (on the affine patch ``w=1``) and its strict
    transform on chart ``(2, 0)``:

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        U = Y.affine_patch(2)
        v0, v1 = U.ambient_space().coordinate_ring().gens()
        p = implicit_plot(U.defining_ideal().gens()[0],
                          (v0, -2, 2), (v1, -2, 2),
                          axes_labels=['u', 'v'])
        sphinx_plot(p)

    .. PLOT::

        from ResolutionOfSingularities import *
        P = ProjectiveSpace(QQ, 2, names=['u', 'v', 'w'])
        u, v, w = P.coordinate_ring().gens()
        Y = P.subscheme(u**2*w - v**3)
        Yr, _ = Resolve(Y)
        key = (2, 0)
        chart = Yr.ambient.smooth_chart(key)
        t, u1 = chart.coordinate_ring.gens()
        f = Yr.ideal(key).gens()[0]
        p = implicit_plot(f, (t, -2, 2), (u1, -2, 2),
                          axes_labels=['t', 'u1'])
        sphinx_plot(p)

    REFERENCES:

    .. [ATW2024] Abramovich, D., Temkin, M. and Włodarczyk, J.,
       *Functorial embedded resolution via weighted blowings up*,
       Algebra and Number Theory, Vol. 18, No. 8, pp. 1557-1587,
       2024. :doi:`10.2140/ant.2024.18.1557`
    """

    return _resolve(Y, int(max_steps))
