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

from sage.all import *
from sage.schemes.affine.affine_subscheme import AlgebraicScheme_subscheme_affine

class WeightedSubscheme(AlgebraicScheme_subscheme_affine):
    r"""
    A weighted subscheme :math:`Z_\bullet=(x_1^{a_1},\dots,x_k^{a_k})`.

    There are two supported forms:

    1. An affine weighted subscheme of an affine scheme :math:`X = \mathrm{Spec}(R)`,
       constructed as ``WeightedSubscheme(X, parameters, invariant)``.
    2. A charted weighted subscheme of an ambient scheme :math:`X`,
       constructed as ``WeightedSubscheme(X, charts={...})``, where ``charts``
       maps chart identifiers to affine :class:`WeightedSubscheme` objects.

    INPUT:

    - ``X`` -- the ambient scheme.
    - ``parameters`` -- list of defining parameters for an affine weighted
      subscheme.
    - ``invariant`` -- list of rational invariants for an affine weighted
      subscheme.
    - ``charts`` -- optional dictionary (or sequence) of chart-wise affine
      weighted subschemes.

    EXAMPLES::

        sage: from ResolutionOfSingularities.weighted.weightings import *
        sage: A.<x,y> = AffineSpace(QQ,2)
        sage: Z = WeightedSubscheme(A, [x,y], [2,3])
        sage: Z.x
        [x, y]
        sage: Z.a
        [2, 3]
        sage: Z.ambient_space()
        Affine Space of dimension 2 over Rational Field

    A charted weighted subscheme::

        sage: P = ProjectiveSpace(QQ, 2, names=['X','Y','Z'])
        sage: X,Y,Zc = P.coordinate_ring().gens()
        sage: A0.<y,z> = AffineSpace(QQ, 2)
        sage: A1.<x,z> = AffineSpace(QQ, 2)
        sage: Z0 = WeightedSubscheme(A0, [y], [2])
        sage: Z1 = WeightedSubscheme(A1, [z], [3])
        sage: W = WeightedSubscheme(P, charts={0: Z0, 1: Z1})
        sage: W.ambient_space() == P
        True
        sage: W.ncharts()
        2
        sage: W.chart(0) is Z0
        True
    """
    
    def __init__(self, X, parameters=None, invariant=None, charts=None):
        if charts is not None:
            if parameters is not None or invariant is not None:
                raise ValueError("cannot specify parameters/invariant together with charts")
            self._charted = True
            self._global_ambient = X
            if isinstance(charts, dict):
                self._charts = dict(charts)
            else:
                self._charts = {index: chart for index, chart in enumerate(charts)}
            if not self._charts:
                raise ValueError("a charted weighted subscheme requires at least one chart")
            for key, chart in self._charts.items():
                if not isinstance(chart, WeightedSubscheme) or getattr(chart, "_charted", False):
                    raise TypeError("chart entries must be affine WeightedSubscheme objects")
            self.x = {key: chart.x for key, chart in self._charts.items()}
            self.a = {key: chart.a for key, chart in self._charts.items()}
            self.marking = {key: chart.marking for key, chart in self._charts.items()}
            self.w = {key: chart.w for key, chart in self._charts.items()}
            return

        if parameters is None or invariant is None:
            raise TypeError("parameters and invariant are required for an affine weighted subscheme")

        self._charted = False
        self._global_ambient = None
        self._charts = None
        AlgebraicScheme_subscheme_affine.__init__(self,X,parameters)

        self.x = parameters
        self.a = invariant
        self.marking = lcm(
            ZZ(lcm(QQ(ai).denominator() for ai in  self.a) * aj) for aj in self.a
        )
        self.w = tuple(ZZ(self.marking/ai) for ai in self.a)

    @classmethod
    def from_charts(cls, X, charts):
        r"""
        Construct a charted weighted subscheme from a chart dictionary or
        sequence of affine weighted subschemes.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: A.<x> = AffineSpace(QQ, 1)
            sage: Z = WeightedSubscheme(A, [x], [2])
            sage: W = WeightedSubscheme.from_charts(A, {0: Z})
            sage: W.chart(0) is Z
            True
        """
        return cls(X, charts=charts)

    def is_charted(self):
        r"""
        Return whether this weighted subscheme is stored chart-wise.

        EXAMPLES::

            sage: from ResolutionOfSingularities import *
            sage: A.<x,y> = AffineSpace(QQ,2)
            sage: WeightedSubscheme(A, [x,y], [2,3]).is_charted()
            False
        """
        return self._charted

    @property
    def charts(self):
        r"""
        Return the dictionary of chart-wise affine weighted subschemes.

        For an affine weighted subscheme this is ``{None: self}``.
        """
        if self._charted:
            return self._charts
        return {None: self}

    @property
    def chart_ambients(self):
        r"""
        Return the affine chart ambient spaces, keyed as in :attr:`charts`.
        """
        return {key: chart.ambient_space() for key, chart in self.charts.items()}

    def __getitem__(self, key):
        r"""Return the affine weighted subscheme on chart ``key``."""
        return self.chart(key)

    def ncharts(self):
        r"""Return the number of charts."""
        return len(self.charts)

    def chart(self, key=None):
        r"""
        Return the affine weighted subscheme on a given chart.

        For an affine weighted subscheme, ``key`` must be ``None``.
        """
        if not self._charted:
            if key is None:
                return self
            raise KeyError(f"unknown chart {key!r} for an affine weighted subscheme")
        if key is None:
            if len(self._charts) == 1:
                return next(iter(self._charts.values()))
            raise ValueError("a chart key is required for a multi-chart weighted subscheme")
        return self._charts[key]

    def ambient_space(self):
        r"""
        Return the ambient scheme.
        """
        if self._charted:
            return self._global_ambient
        return super().ambient_space()

    def _require_affine(self):
        """Raise if called on a charted weighted subscheme."""
        if self._charted:
            raise NotImplementedError(
                "this operation is only defined on an affine chart; use .chart(key) first"
            )

    def _repr_(self):
        r"""
        String representation of the :class:`WeightedSubscheme`.

        EXAMPLE:: 

            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: A.<x,y> = AffineSpace(QQ,2)
            sage: Z = WeightedSubscheme(A, [x,y], [2,3])
            sage: Z
            Weighted subscheme of Affine Space of dimension 2 over Rational Field defined by parameters [x, y] and invariant [2, 3]
        """
        if self._charted:
            return (
                f"Weighted subscheme of {self._global_ambient} "
                f"described in charts {tuple(self._charts)}"
            )
        return (f"Weighted subscheme of {self.ambient_space()} defined by parameters {self.x} and invariant {self.a}")

    def _latex_(self):
        r"""
        LaTeX representation the :class:`WeightedSubscheme`.
        """
        from sage.misc.latex import latex
        if self._charted:
            return (
                rf"\text{{Weighted subscheme of }} {latex(self._global_ambient)} "
                rf"\text{{described in charts }} {list(self._charts)}"
            )
        weighted_params = [rf"({latex(xx)})^{{{latex(aa)}}}" for xx, aa in zip(self.x, self.a)]
        params_str = ", ".join(weighted_params)
        return (rf"\text{{Weighted subscheme of }} {latex(self.ambient_space())} "
                rf"\text{{ defined by }} \mathbb{{Q}}\text{{-ideal }} ({params_str})")

    def defining_ideal(self):
        """Return the defining ideal of an affine weighted subscheme."""
        if self._charted:
            raise NotImplementedError(
                "defining_ideal() is only defined chart-wise; use .chart(key).defining_ideal()"
            )
        return super().defining_ideal()
        
    def codim(self):
        r"""
        The codimension of the underlying subscheme. If :math:`Z_\bullet=(x_1^{a_1},\dots,x_k^{a_k})`, then this is :math:`\mathrm{codim}(Z_\bullet) = k`.
        
        EXAMPLE:: 

            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: A.<x,y> = AffineSpace(QQ,2)
            sage: Z = WeightedSubscheme(A, [x,y], [2,3])
            sage: Z.codim()
            2 
        """
        self._require_affine()
        return len(self.x)

    def dim(self):
        r"""
        The dimension of the underlying subscheme. If :math:`Z_\bullet=(x_1^{a_1},\dots,x_k^{a_k})`, then this is :math:`\mathrm{dim}(Z_\bullet) = n - k`.
        
        EXAMPLE:: 

            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: A.<x,y> = AffineSpace(QQ,2)
            sage: Z = WeightedSubscheme(A, [x,y], [2,3])
            sage: Z.dim()
            0
        """
        self._require_affine()
        return self.ambient_space().dimension() - self.codim()

    def complete_parameters(self):  
        r"""
        Complete the defining parameters of :math:`Z_\bullet = (x_1^{a_1},\dots,x_k^{a_k})`
        to a system of parameters :math:`x_1,\dots,x_k,y_{k+1},\dots,y_n` for the ambient space :math:`X = \mathrm{Spec}(R)`, where :math:`n` is the 
        ambient dimension.

        EXAMPLES::
            
            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: X.<x,y,z> = AffineSpace(QQ, 3)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3]) 
            sage: Z.complete_parameters()
            [x, y, z]
        """
        self._require_affine()
        from sage.calculus.functions import jacobian
        
        R = self.ambient_space().coordinate_ring()
        G, n = R.gens(), R.ngens(),  #standard coordinates, ambient dimension
        
        # Add algebraically independent coordinates one by one
        parameters = [*self.x]
        for g in G:
            if len(parameters)==n: break 
            # if g is independent from the current parameters, add it to the list
            if jacobian(parameters+[g], G).rank() == len(parameters)+1:
                parameters.append(g)
        return parameters 

    @cached_method
    def weight_filtration(self, n):
        r"""
        The n-th level of the corresponding weight filtration on the coordinate ring.
        
        EXAMPLE::

            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3]) 
            sage: for n in range(5):
            ....:     Z.weight_filtration(n)
            ....:
            Ideal (1) of Multivariate Polynomial Ring in x, y over Rational Field
            Ideal (x, y) of Multivariate Polynomial Ring in x, y over Rational Field
            Ideal (x, y) of Multivariate Polynomial Ring in x, y over Rational Field
            Ideal (y^2, x) of Multivariate Polynomial Ring in x, y over Rational Field
            Ideal (x^2, x*y, y^2) of Multivariate Polynomial Ring in x, y over Rational Field
        """
      
        self._require_affine()
        k = len(self.w)
        bounds = [n // w + 1 for w in self.w]
        generator_powers = []
        for p in cartesian_product([range(b+1) for b in bounds]):
            if sum(p[i]*self.w[i] for i in range(k)) >= n:
                generator_powers.append(p)
        
        gens = []
        for p in generator_powers:
            gen = 1
            for i in range(k):
                gen = gen*(self.x[i]**p[i])
            gens.append(gen)

        A = self.ambient_space()
        R = A.coordinate_ring()
        Fn = R.ideal(R.ideal(gens).groebner_basis())
        return Fn
        
    def weighted_ord(self,I): 
        r"""
        The weighted order of vanishing of an ideal or polynomial :math:`I`.
        
        EXAMPLE::

            sage: from ResolutionOfSingularities.weighted.weightings import *
            sage: X.<x,y> = AffineSpace(QQ, 2)
            sage: Z = WeightedSubscheme(X, [x, y], [2, 3]) 
            sage: Z.weighted_ord(x*y)
            5
            sage: Z.weighted_ord(y^3 + x^2)
            6
            sage: I = X.coordinate_ring().ideal(x*y, y^3 + x^2)
            sage: Z.weighted_ord(I)
            5
        """
        self._require_affine()
        # 1. Check if 'I' is an Ideal or a single element
        if hasattr(I, 'gens'):
            generators = I.gens()
        else:
            generators = [I]
        
        from sage.all import oo
        orders = []
        for g in generators:
            if g != 0:
                order = 0
                while g in self.weight_filtration(order):
                    order += 1
                order -= 1 #compensation
            else:
                order = oo #Force it to be infinity
            
            orders.append(order)
        return min(orders)

    def weight_of_multivector(self,xi):
        r"""Return the weighted order of a multivector field ``xi``."""
        self._require_affine()
        #0. Access some variables for later:
        n = self.ambient_space().dimension() #dimension of ambient space
        M = xi.domain() #The manifold that xi is defined on
        
        #1. Complete the weighted coordinates (y1,...,yl) to a full system of coordinates (y1,...,yn):
        Y = self.complete_parameters()
        #... and manually set the weights of the new coordinates to zero:
        full_w = self.w + tuple(0 for _ in range(n - len(self.x)))
    
        #2. Coordinate Transformation from standard coords to weighted coords:
        coord_names = " ".join(f"y_{i}" for i in range(1, n + 1)) #The names of the weighted coordinates
        V = next((c for c in M.atlas() if c[:]==coord_names), None) #First check if it exists already (it will be a global variable)
        if V is None:
            U = M.default_chart() #The standard coordinates
            V = M.chart(coord_names) #The weighted coordinates
            U_to_V = U.transition_map(V, Y) #The transition functions
                
        #3. Compute the weights:
        component_weights = []
        for indices,coeff in xi.components(V.frame()).items():
            w = self.weighted_ord(coeff) - sum([full_w[i] for i in indices])
            component_weights.append(w)
        
        return min(component_weights)

    def is_admissible(self, I):
        r"""Return whether ``weighted_ord(I) >= marking``."""
        self._require_affine()
        return self.weighted_ord(I) >= self.marking


    def is_Poisson_admissible(self, pi):
        r"""Return whether the weighted order of ``pi`` is non-negative."""
        self._require_affine()
        return self.weight_of_multivector(pi) >= 0
