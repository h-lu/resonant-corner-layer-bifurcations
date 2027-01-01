module
public import Resonant.PairContour.Action

@[expose] public noncomputable section
namespace Corner.PairContour
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {S : Scale} {P Q : Problem S} {R : Resolution P}
  {u w y f g : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε γ : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
  {p q : Strip.Plane} {l : ℤ} {σ : Bool} {z ξ : ℂ} {e : Meridian.H}

def minor (u w f g : graph S.A) := ⟪u,f⟫_ℂ * ⟪w,g⟫_ℂ - ⟪u,g⟫_ℂ * ⟪w,f⟫_ℂ

def den (T : Op S) (a r : ℝ) (u w : graph S.A) :=
  minor u w (Meridian.base S (select T a r u)) (Meridian.base S (select T a r w))

def num (T : Op S) (a r : ℝ) (u w : graph S.A) :=
  minor u w (T (select T a r u)) (Meridian.base S (select T a r w)) +
  minor u w (Meridian.base S (select T a r u)) (T (select T a r w))

lemma entry (R : Resolution P) (i j : ℕ) :
    ⟪R.vec i,Meridian.base S (R.vec j)⟫_ℂ = if i = j then 1 else 0 := by
  change ⟪R.vec i,dual S (J S.A (R.vec j))⟫_ℂ = _
  rw [dual_pair,R.image,← pin_apply,vector]

lemma normalization (ho : Off R a r) (hr : 0 < r) (hij : i ≠ j) (hd : IsPair R a r i j) :
    den P.T a r (R.vec i) (R.vec j) = 1 := by
  rw [den,fix ho hr ((hd _).mpr (Or.inl rfl)),fix ho hr ((hd _).mpr (Or.inr rfl)),minor]
  rw [entry,entry,entry,entry]
  simp [hij]

lemma algebra (u w y f : graph S.A) (x z α β χ τ : ℂ) :
    minor u w (α • x • y + β • z • f) (χ • y + τ • f) +
      minor u w (α • y + β • f) (χ • x • y + τ • z • f) =
    (x + z) * minor u w (α • y + β • f) (χ • y + τ • f) := by
  simp only [minor,inner_add_right,inner_scale_right]
  ring

lemma trace (ho : Off R a r) (hr : 0 < r) (hij : i ≠ j) (hd : IsPair R a r i j)
    (u w : graph S.A) :
    num P.T a r u w = ((R.val i:ℂ) + R.val j) * den P.T a r u w := by
  have hT (k : ℕ) : P.T (R.vec k) = (R.val k:ℂ) • Meridian.base S (R.vec k) := R.eig k
  simp only [num,den,pair ho hr hij hd,map_add,map_smul,hT]
  exact algebra ..

end Corner.PairContour
