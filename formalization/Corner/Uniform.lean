module
public import Corner.Comparison
public import Corner.Directions

@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {N : ℕ}

/-! Common cutoffs, compact smooth families and bounded first variations.
Both fixed-domain and moving-domain versions use the smooth topology up to the boundary. -/

def CompactData (d : Data N) (S : Set (Data N)) :=
  (∀ a ∈ S, Geometry a ∧ a.Ω = d.Ω ∧ a.r₀ = d.r₀) ∧
  (∃ c > 0, ∀ a ∈ S, ∀ y ∈ a.surface, c ≤ a.κ y) ∧
  ∀ u : ℕ → Data N, (∀ n, u n ∈ S) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a ∈ S, ∀ l : ℕ, ∀ ε > 0, ∀ᶠ i in atTop,
      Close d l ε (u (s i)).p a.p ∧ Close d l ε (u (s i)).q a.q

def BoundedDirections (d : Data N) (Y : Set (Field N)) :=
  (∀ g ∈ Y, Smooth d.closed g) ∧ ∀ j : ℕ, ∃ C > 0, ∀ g ∈ Y, Close d j C g 0

/-- A change of domain coordinates, including smoothness of both maps at
the boundary. The maps are representatives on ambient neighbourhoods. -/
def DomainChart (a e : Data N) (Φ : E N → E N) :=
  ∃ Ψ : E N → E N, (∀ x ∈ a.closed, ContDiffAt ℝ ∞ Φ x ∧ Φ x ∈ e.closed ∧ Ψ (Φ x) = x) ∧
    (∀ y ∈ e.closed, ContDiffAt ℝ ∞ Ψ y ∧ Ψ y ∈ a.closed ∧ Φ (Ψ y) = y) ∧
    MapsTo Φ a.Ω e.Ω ∧ MapsTo Ψ e.Ω a.Ω

/-- Compactness also allowing the domain to vary. Pull back along smooth
changes of coordinates converging to the identity on the limiting closure.
The tube radii have a common positive lower bound. -/
def SmoothCompactData (S : Set (Data N)) :=
  (∀ a ∈ S, Geometry a) ∧ (∃ c > 0, ∀ a ∈ S, c ≤ a.r₀ ∧ ∀ y ∈ a.surface, c ≤ a.κ y) ∧
  ∀ u : ℕ → Data N, (∀ n, u n ∈ S) →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ a ∈ S, ∃ Φ : ℕ → E N → E N,
      (∀ i, DomainChart a (u (s i)) (Φ i)) ∧ Tendsto (fun i => (u (s i)).r₀) atTop (𝓝 a.r₀) ∧
      ∀ l : ℕ, ∀ ε > 0, ∀ᶠ i in atTop,
        (∀ j ≤ l, ∀ x ∈ a.closed, ‖iteratedFDeriv ℝ j (fun y => Φ i y - y) x‖ < ε) ∧
        Close a l ε ((u (s i)).p ∘ Φ i) a.p ∧ Close a l ε ((u (s i)).q ∘ Φ i) a.q

abbrev Refs (N : ℕ) := Data N → Set (E N) → Family N
abbrev Jets (N : ℕ) := Data N → Set (E N) → Coeff N
abbrev Directions (N : ℕ) := Data N → Set (Field N)

def UniformDirections (S : Set (Data N)) (Y : Directions N) :=
  (∀ a ∈ S, ∀ g ∈ Y a, Smooth a.closed g) ∧
  ∀ k, ∃ C > 0, ∀ a ∈ S, ∀ g ∈ Y a, Close a k C g 0

def vary (a : Data N) (g : Field N) (t : ℝ) := a.mean (a.p + t • g)

def Along (a : Data N) (Y : Set (Field N)) (f : Data N → ℝ) (b : ℝ) :=
  |f a| ≤ b ∧ ∀ g ∈ Y, DifferentiableAt ℝ (fun t => f (vary a g t)) 0 ∧
    |deriv (fun t => f (vary a g t)) 0| ≤ b

/-- One smooth first variation, tested in every spatial norm on K.
For hypersurface estimates we additionally test each projected tensor entry.
The derivative of each jet is the jet of the same v. -/
def FieldVariation (a : Data N) (K : Set (E N)) (f : ℝ → Field N) (v : Field N) :=
  Smooth K v ∧ UniformFirst K f v ∧ (∀ᶠ t in 𝓝 (0 : ℝ), Smooth K (f t)) ∧
  (∀ k : ℕ, UniformFirst K (fun t => iteratedFDeriv ℝ k (f t)) (iteratedFDeriv ℝ k v)) ∧
  (K = a.surface → ∀ k : ℕ,
    UniformFirst (K ×ˢ (univ : Set (Fin k → Fin N)))
      (fun t z => cov a (f t) k z.1 (fun i => EuclideanSpace.single (z.2 i) 1))
      (fun z => cov a v k z.1 (fun i => EuclideanSpace.single (z.2 i) 1)))

def AlongField (a : Data N) (Y : Set (Field N)) (K : Set (E N)) (f : Data N → Field N)
    (L : Field N → ℝ) (b : ℝ) :=
  Smooth K (f a) ∧ L (f a) ≤ b ∧ ∀ g ∈ Y, ∃ v,
    FieldVariation a K (fun t => f (vary a g t)) v ∧ L v ≤ b

def RegularReferenceAt (a : Data N) (U : Family N) (h : ℝ) :=
  Neumann a (U h) ∧ ∀ x ∈ a.closed, ContDiffAt ℝ ∞ (Function.uncurry U) (h,x)

/-- One threshold for every datum, label, direction and nearby mean. This
also provides joint regularity before differentiating logarithmic or normal
coordinates. Only p varies along the paths, so D and the tube stay fixed. -/
def CommonRegularity (S : Set (Data N)) (Y : Directions N) (U : Refs N) (W : Jets N) :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    RegularReferenceAt a (U a D) h ∧
    ∀ g ∈ Y a, ∀ t ∈ Ioo (-1 : ℝ) 1,
      let e := vary a g t
      RegularReferenceAt e (U e D) h ∧
      (∀ x ∈ a.closed, ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × E N => U (vary a g z.1.1) D z.1.2 z.2) ((t,h),x)) ∧
      ∀ l, ∀ y ∈ a.surface, ∀ s, ContDiffAt ℝ ∞
        (fun z : (ℝ × E N) × ℝ => W (vary a g z.1.1) D l z.1.2 z.2) ((t,y),s)

def CommonReferences (v : Normal) (S : Set (Data N)) (Y : Directions N) (U : Refs N)
    (W : Jets N) (χ χb : Line) (b : ℝ) :=
  CommonRegularity S Y U W ∧
  (∀ a ∈ S, ∀ D, Label a D → Reference v a D (U a D) ∧
    Expansion v a D (U a D) (W a D) ∧ Composite v a D (U a D) χ χb b) ∧
  ∀ a ∈ S, ∀ e ∈ S, ∀ D F, Label a D → Label e F →
    ∀ y ∈ a.surface ∩ e.surface, (y ∈ D ↔ y ∈ F) →
      JetEq {y} a.q e.q → JetEq {y} (Lap a.p) (Lap e.p) →
      ∀ i s, W a D i y s = W e F i y s

/-- Symbol bounds for the coefficients on the same collection. -/
def UniformCoefficients (S : Set (Data N)) (Y : Directions N) (W : Jets N) :=
  ∀ l j k : ℕ, ∃ C > 0, ∀ a ∈ S, ∀ D, Label a D → ∀ y ∈ a.surface, ∀ s,
    AlongField a (Y a) a.surface (fun e z => iteratedDeriv k (W e D l z) s)
      (fun f => covNorm a f j y) (C*(Real.sqrt (1+s^2))^((l : ℤ)+1-k))

def UniformResidual (S : Set (Data N)) (Y : Directions N) (U : Refs N) :=
  ∀ j l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ a ∈ S, ∀ D, Label a D → ∀ x ∈ a.closed,
      AlongField a (Y a) a.closed (fun e z => logD j (fun u => residual e (U e D) u z) h)
        (fun f => ‖iteratedFDeriv ℝ l f x‖) (C*h^K)

def UniformWeights (S : Set (Data N)) (Y : Directions N) (U : Refs N) :=
  ∃ c > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D → ∀ x ∈ a.closed,
    c*weight a h x-C ≤ Z a (U a D) h x ∧
    ∀ i ≤ 1, Along a (Y a) (fun e => logD i (fun u => Z e (U e D) u x) h) (C*weight a h x)

def UniformExpansion (S : Set (Data N)) (Y : Directions N) (U : Refs N) (W : Jets N) :=
  ∀ l i j k : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ a ∈ S, ∀ D, Label a D → ∀ y ∈ a.surface, ∀ s : ℝ, |h*s| ≤ Real.sqrt h →
      AlongField a (Y a) a.surface (fun e z => iteratedDeriv k
          (fun t => logD i (fun u => jetError e (U e D) (W e D) l u z t) h) s)
        (fun f => covNorm a f j y) (C*h^(l+1)*(Real.sqrt (1+s^2))^(l+2))

def UniformComposite (v : Normal) (S : Set (Data N)) (Y : Directions N)
    (U : Refs N) (χ χb : Line) (b : ℝ) :=
  (∀ i j : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    ∀ y ∈ a.surface, ∀ r : ℝ, |r| < a.r₀ →
      AlongField a (Y a) a.surface (fun e z => logD i (fun u =>
        traceError e (U e D u) r z - innerTerm v e D χ u z r) h)
        (fun f => covNorm a f j y) (C*h^3/(h+|a.q (a.atR y r)|))) ∧
  (∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    ∀ z ∈ frontier a.Ω, ∀ n, Outward a.Ω z n → ∀ s ∈ Ico 0 b,
      let x := z - s • n
      Along a (Y a) (fun e => logD i (fun u => U e D u x - e.m x - boundaryTerm e χb u z n s) h)
        (C*h^3/(h+|a.q x|))) ∧
  (∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D →
    ∀ x ∈ a.closed \ a.strip, b ≤ Metric.infDist x (frontier a.Ω) →
      Along a (Y a) (fun e => logD i (fun u => U e D u x - e.m x) h) (C*h^3/(h+|a.q x|)))

def UniformRecovery (S : Set (Data N)) (U : Refs N) :=
  ∀ M θ, Orders M θ →
  (∀ B > 0, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ u, Member a B M θ h u →
    (∃! D, Label a D ∧ ProfileSign a D u) ∧
    ∀ D, Label a D → ProfileSign a D u → SupLE a (u - U a D h) (C*h^(1+m₀ M θ))) ∧
  ∀ᶠ B in atTop, ∃ c > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ D, Label a D → ∀ u,
    Solves a h u → SupLE a (u - U a D h) (c*h^(1+m₀ M θ)) → Layer a D B M θ h u

/-- Polynomial losses in every fixed mixed order on the common reference.
In addition to the sharp low-order weights, these are used for localization. -/
def UniformPotential (S : Set (Data N)) (Y : Directions N) (U : Refs N) :=
  ∀ j l : ℕ, ∃ C > (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ a ∈ S, ∀ D, Label a D → ∀ x ∈ a.closed,
      AlongField a (Y a) a.closed
        (fun e z => logD j (fun u => Z e (U e D) u z) h)
        (fun f => ‖iteratedFDeriv ℝ l f x‖) (C*h^(-C))

def ReferenceBounds (v : Normal) (S : Set (Data N)) (Y : Directions N) (U : Refs N)
    (W : Jets N) (χ χb : Line) (b : ℝ) :=
  CommonReferences v S Y U W χ χb b ∧ UniformResidual S Y U ∧
  UniformWeights S Y U ∧ UniformPotential S Y U ∧ UniformCoefficients S Y W ∧
  UniformExpansion S Y U W ∧ UniformComposite v S Y U χ χb b

/-- Either comparison operator can be a true linearization. The same
flat envelope δ controls the allowed scaled errors over the entire family. -/
def ComparisonField (d : Data N) (D : Set (E N)) (U : Family N)
    (h δ : ℝ) (u : Field N) :=
  Same d u (U h) ∨ (Solves d h u ∧ ProfileSign d D u ∧ SupLE d (u - U h) (h*|δ|))

def CommonLowerJets (d e : Data N) (D : Set (E N)) :=
  D.Nonempty ∧ Label d D ∧ Label e D ∧ JetEq D d.q e.q ∧ JetEq D (Lap d.p) (Lap e.p)

/-- Proposition 4.3, including the uniformity at the end of its proof.
Both cutoffs are fixed before the orders, the small h threshold before
the pair of problems and the index. A common direction sign is used for
all orders even when the two physical domains are different. -/
def UniformLocalSpectrum (S : Set (Data N)) (U V : Refs N) :=
  ∃ c > 0, ∃ r > 0,
    (∀ a ∈ S, r < a.r₀) ∧
    (∀ a ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets a e D →
      a.tube D (Ioo (-r) r) = e.tube D (Ioo (-r) r)) ∧
    ∀ δ, Flat δ → ∀ L > (0 : ℝ), ∀ k : ℕ, ∀ K > (0 : ℝ), ∃ C > 0,
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ a ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets a e D →
        ∀ u w, ComparisonField a D (U a D) h (δ h) u →
          ComparisonField e D (V e D) h (δ h) w →
          LowClose a e h u w c (C*h^K) ∧
          CompareSimple a e (a.tube D (Ioo (-r) r)) (U a D) (V e D) u w h c L k (C*h^K)

/-- The same chosen reference supplies all four conclusions. -/
def CompactReferences (v : Normal) (S : Set (Data N)) (Y : Directions N) :=
  ∃ U W χ χb b, ReferenceBounds v S Y U W χ χb b ∧ UniformRecovery S U ∧
    UniformLocalSpectrum S U U

end Corner
