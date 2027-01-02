module
public import Resonant.RankOne.Gap

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


variable {μ : ℝ} {A : Resolution B h f} {A' : Resolution B h g}

lemma lifted_distance (he : A'.base = A.base + h • w) (j : ℕ) :
    |A'.val j - A.val j| ≤ 2*‖w‖ := by
  have hh := A.pos
  have ht := minmax_dist A'.spec A.spec A'.base_eq A.base_eq j
  have hp : pot (h^3) A'.base - pot (h^3) A.base = (2/h^2) • w := by
    rw [he,pot,pot,← smul_sub,sub_sub_sub_cancel_right,add_sub_cancel_left,smul_smul]
    congr 1
    field_simp
  rw [dist_eq_norm,hp,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (2:ℝ)/h^2),
    ← sub_div,abs_div,abs_of_pos (pow_pos hh 2),div_mul_eq_mul_div] at ht
  exact (div_le_div_iff_of_pos_right (pow_pos hh 2)).mp ht

lemma Alone.shift (ha : Alone A i (3*a/4) b) (he : A'.base = A.base + h • w)
    (hw : ‖w‖ ≤ a/8) (hμ : Level B.d h g μ) (hl : |μ| < a/3) :
    Alone A' i (a/3) μ := by
  have h₁ (j) (hj : j ≠ i) : a/3 ≤ |A'.val j| := by
    have hd := lifted_distance he j
    have hh := abs_sub_abs_le_abs_sub (A.val j) (A'.val j)
    rw [abs_sub_comm] at hh
    linarith only [hd,hw,hh,ha.away j hj,hl,abs_nonneg μ]
  obtain ⟨j,hj⟩ := occurs_of_level A' hμ
  have hi : j = i := by_contra fun hn =>
    hl.not_ge (hj ▸ h₁ j hn)
  exact ⟨hi ▸ hj,hl,h₁⟩

lemma alone_of_margin (hm : Margin B U h i a) :
    Alone hm.reg.spectrum i (3*a/4) (level B U i h) := by
  refine ⟨(hm.reg.level i).symm,by linarith [hm.pos,hm.center],?_⟩
  intro j hj
  simpa only [hm.reg.level] using! hm.away j hj

lemma perturb (ha : Alone A i (3*a/4) b) (hf : ClassicalField B.d g)
    (he : Realizes B g (A.base + h • w)) (hw : ‖w‖ ≤ a/8)
    (hμ : Level B.d h g μ) (hl : |μ| < a/3) :
    OnlyLevel B.d h g (a/3) μ ∧ SignedInertia B.d h g i μ := by
  obtain ⟨A'⟩ := resolution B A.pos hf
  have he' : A'.base = A.base + h • w :=
    ContinuousMap.ext fun x => (A'.base_eq x).symm.trans (he x)
  have hb := ha.shift he' hw hμ hl
  exact ⟨hb.only,hb.signed⟩

lemma signed_congr (hμ : SignedInertia d h f i μ) {Y : ℝ} (hz : Y = 0 → μ = 0)
    (hp : Y ≠ 0 → 0 < μ * Y) : SignedInertia d h f i Y := by
  rcases lt_trichotomy Y 0 with h|h|h
  · have hm : μ < 0 := neg_of_mul_pos_left (hp h.ne) h.le
    simpa only [SignedInertia,ite_eq_left hm,ite_eq_left h,ite_eq_right hm.ne,ite_eq_right h.ne] using hμ
  · rwa [h,← hz h]
  have hm : 0 < μ := pos_of_mul_pos_left (hp h.ne') h.le
  simpa only [SignedInertia,ite_eq_right hm.not_gt,ite_eq_right h.not_gt,ite_eq_right hm.ne',ite_eq_right h.ne'] using hμ

end Corner.RankOne
