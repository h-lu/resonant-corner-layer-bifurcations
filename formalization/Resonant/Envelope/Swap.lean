module
public import Resonant.Envelope.Phase

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


abbrev Plane := ℝ × ℝ

def swap (F : ℝ → Line) (p : Plane) := F p.2 p.1

lemma Pulse.reg (hf : Pulse F) : ContDiff ℝ ∞ (swap F) :=
  (smooth (hf.sym 0)).comp (contDiff_snd.prodMk contDiff_fst)

lemma Pulse.bound (hf : Pulse F) (j : ℕ) :
    ∃ C > 0, ∀ z x, (1+|z|)^j * |F x z| ≤ C := by
  obtain ⟨C,hC,hb⟩ := (hf.1 (-(j:ℤ))).bound.weight
    (subset_univ (Icc 0 period)) isCompact_Icc
  refine ⟨C,hC,fun z x => ?_⟩
  obtain ⟨y,hy,he⟩ := hf.2.exists_mem_Ico₀ Meridian.positive x
  have hu := hb y (Ico_subset_Icc_self hy) z
  rw [zpow_neg,zpow_natCast,← div_eq_mul_inv,le_div_iff₀' (by positivity)] at hu
  exact he ▸ hu

def insert (A : Plane →L[ℝ] ℝ) : ℝ →L[ℝ] Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight A

lemma Pulse.split (hf : Pulse F) :
    fderiv ℝ (swap F) = insert (ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ swap (normal F) +
      insert (ContinuousLinearMap.snd ℝ ℝ ℝ) ∘ swap (circle F) := by
  funext ⟨z,x⟩
  have he := (hf.reg.differentiable (by simp) (z,x)).hasFDerivAt
  have h₁ := (he.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z x))).deriv
  have hz : normal F x z = fderiv ℝ (swap F) (z,x) (1,0) :=
    h₁
  have hx : circle F x z = fderiv ℝ (swap F) (z,x) (0,1) :=
    ((hf.reg.differentiable (by simp) (z,x)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x z).prodMk (hasDerivAt_id' x))).deriv
  apply ContinuousLinearMap.ext
  intro q
  change fderiv ℝ (swap F) (z,x) q = normal F x z * q.1 + circle F x z * q.2
  rw [hz,hx]
  have hh : q.1 • ((1,0):Plane) + q.2 • ((0,1):Plane) = q := by ext <;> simp
  have hu := congrArg (fderiv ℝ (swap F) (z,x)) hh
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hu
  rw [← hu]
  ring


end Corner.Envelope
