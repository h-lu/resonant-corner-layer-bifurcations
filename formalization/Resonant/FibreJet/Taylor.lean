module
public import Resonant.FibreJet.Shift

@[expose] public noncomputable section
namespace Corner.FibreJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE
variable {E₀ E₁ E₂ : Plane → ℝ → Line} {A : ℝ → Line} {I : Set ℝ} {S : ℕ → Profile}
open ShapeTaylor
open ShapeMetric (second radial_second)
open ShapeDefect (trunc_congr base_eq drs dxs Prefix qterm pterm q_order p_order)
open FibreShape (height Positive radial_height)
variable {l : ℕ}
variable {L : Drift P}

lemma uniform (D : ShapeSlide.Domain I K) (hf : Radial I F) (n : ℕ) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ ρ ∈ K, ∀ x, ContDiffAt ℝ n (F (ρ,x)) r := by
  have hc := D.compact.prod (isCompact_Icc (a := 0) (b := period))
  have he : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ K ×ˢ Icc 0 period, ContDiffAt ℝ n (F p) r := by
    apply hc.eventually_forall_of_forall_eventually
    intro q hq
    have ha := (hf.smooth q ⟨D.inside hq.1,trivial⟩).of_le (by simp : (n:ℕ∞ω) ≤ ∞)
    have ht : Tendsto Prod.swap (𝓝 ((0:ℝ),q)) (𝓝 (q,0)) := continuous_swap.tendsto _
    filter_upwards [ht.eventually (ha.eventually (by simp))] with y h
    exact h.comp (f := fun r => (y.2,r)) y.1 (contDiffAt_const.prodMk contDiffAt_id)
  filter_upwards [he] with r hr ρ hρ x
  obtain ⟨y,hy,heq⟩ := (show Function.Periodic (fun x => F (ρ,x)) period from
    hf.periodic ρ (D.inside hρ)).exists_mem_Ico₀ Meridian.positive x
  exact heq.symm ▸ hr (ρ,y) ⟨hρ,Ico_subset_Icc_self hy⟩

lemma scalar (hf : ∀ r ∈ uIcc 0 t, ContDiffAt ℝ (n+1 : ℕ) f r)
    (hb : ∀ r ∈ uIcc 0 t, |iteratedDeriv (n+1) f r| ≤ C) :
    |f t - ShapeLimit.poly f n t| ≤ C / (n+1).factorial * |t|^(n+1) := by
  by_cases he : 0 = t
  · subst t
    rw [ShapeLimit.poly,Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; rw [zero_pow hi,zero_mul,zero_div]
    simp
  have ho : ContDiffOn ℝ (n+1) f (uIcc 0 t) :=
    fun r hr => by simpa only [Nat.cast_add,Nat.cast_one] using (hf r hr).contDiffWithinAt
  obtain ⟨r,hr,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv he ho
  have hm : taylorWithinEval f n (uIcc 0 t) 0 t = ShapeLimit.poly f n t := by
    simp only [taylor_within_apply,sub_zero,smul_eq_mul,ShapeLimit.poly]
    apply Finset.sum_congr rfl
    intro i hi
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc he)
      ((hf 0 left_mem_uIcc).of_le (by exact_mod_cast (Finset.mem_range.mp hi).le)) left_mem_uIcc]
    ring
  rw [← hm,h,sub_zero,abs_div,abs_mul,abs_pow,abs_of_pos (by positivity : (0:ℝ) < (n+1).factorial),
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb _ (Ioo_subset_Icc_self hr)) (by positivity)) (by positivity)

end Corner.FibreJet
