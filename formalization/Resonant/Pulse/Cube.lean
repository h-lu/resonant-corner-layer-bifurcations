module
public import Corner.Pulses

@[expose] public noncomputable section
namespace Corner.Pulse
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y : E N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c h r s t C ε L A : ℝ} {H : ℕ → ℝ}
  {v : Normal} {U V : Family N} {f g u w χ η : Line} {q : Field N}
  {ι : Type} {l : Filter ι}


variable {x₀ x₁ : Controls} {F : Controls → ℝ}

abbrev cubeSet := {r : Controls | Box r}

lemma box_iff : Box x₀ ↔ ∀ i, ‖x₀ i‖ ≤ 1 := by
  simp only [Box,Prod.norm_def,max_le_iff,Real.norm_eq_abs]

lemma compact : IsCompact cubeSet := by
  have h : cubeSet = {r : Controls | ∀ i, r i ∈ closedBall (0 : ℝ × ℝ) 1} := by
    ext r
    simp only [cubeSet,mem_ofPred_eq,box_iff,mem_closedBall,dist_zero_right]
  rw [h]
  exact isCompact_pi_infinite (fun _ => isCompact_closedBall ..)

lemma zero : Box 0 := by simp [Box]

lemma convex : Convex ℝ cubeSet := by
  intro r hr s hs a b ha hb hab
  rw [mem_ofPred_eq,box_iff]
  intro i
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha (box_iff.mp hr i))
    (mul_le_of_le_one_right hb (box_iff.mp hs i))).trans_eq hab

def gap (x y : Controls) := ⨆ i, ‖x i - y i‖

lemma gap_bdd (hx : Box x₀) (hy : Box x₁) :
    BddAbove (range fun i => ‖x₀ i - x₁ i‖) := by
  refine ⟨2,?_⟩
  rintro _ ⟨i,rfl⟩
  exact (norm_sub_le ..).trans ((add_le_add (box_iff.mp hx i)
    (box_iff.mp hy i)).trans_eq (by norm_num))

lemma gap_at (hx : Box x₀) (hy : Box x₁) (i : ℕ) :
    ‖x₀ i - x₁ i‖ ≤ gap x₀ x₁ := le_ciSup (gap_bdd hx hy) i

lemma gap_nonneg (hx : Box x₀) (hy : Box x₁) : 0 ≤ gap x₀ x₁ :=
  (norm_nonneg _).trans (gap_at hx hy 0)

lemma eq_of_gap (hx : Box x₀) (hy : Box x₁) (he : gap x₀ x₁ ≤ 0) :
    x₀ = x₁ := by
  funext i
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((gap_at hx hy i).trans he))

lemma parametrize (hx : Box x₀) (hy : Box x₁) (hg : 0 < gap x₁ x₀) :
    ∃ u, Box u ∧ move x₀ u (gap x₁ x₀) = x₁ ∧
      ∀ t ∈ Icc 0 (gap x₁ x₀), Box (move x₀ u t) := by
  let g := gap x₁ x₀
  let u := g⁻¹ • (x₁ - x₀)
  refine ⟨u,box_iff.mpr fun i => ?_,?_,fun t ht => ?_⟩
  · rw [show u i = g⁻¹ • (x₁ i - x₀ i) from rfl,norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hg).le,inv_mul_le_iff₀ hg,mul_one]
    exact gap_at hy hx i
  · change x₀ + g • (g⁻¹ • (x₁-x₀)) = _
    rw [smul_inv_smul₀ hg.ne',add_sub_cancel]
  have hh := div_le_one_of_le₀ ht.2 hg.le
  have hm : move x₀ u t = (1-t/g) • x₀ + (t/g) • x₁ := by
    simp only [move,u,smul_smul,smul_sub,sub_smul,one_smul,div_eq_mul_inv]
    abel
  rw [hm]
  exact convex hx hy (sub_nonneg.mpr hh) (div_nonneg ht.1 hg.le) (sub_add_cancel ..)

lemma estimate (hf : SquareBound F a) (hx : Box x₀) (hy : Box x₁) :
    |F x₀ - F x₁| ≤ a * gap x₀ x₁ := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hf _ hx).1
  rcases (gap_nonneg hx hy).eq_or_lt with he|he
  · rw [eq_of_gap hx hy he.ge,sub_self,abs_zero]
    exact mul_nonneg ha (gap_nonneg hy hy)
  obtain ⟨u,hu,he',hs⟩ := parametrize hy hx he
  let f := fun t => F (move x₁ u t)
  have hd : ∀ t ∈ Icc 0 (gap x₀ x₁), DifferentiableAt ℝ f t ∧ ‖deriv f t‖ ≤ a := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := (hf _ (hs t ht)).2 _ hu
    have hh := h₁.hasDerivAt.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    have hk : HasDerivAt f (deriv (fun s => F (move (move x₁ u t) u s)) 0) t := by
      rw [mul_one] at hh
      have ha : (fun s => F (move (move x₁ u t) u s)) ∘ (fun z => z-t) = f := by
        funext s
        simp only [f,Function.comp_apply,move,add_assoc,← add_smul,add_sub_cancel]
      rwa [ha] at hh
    exact ⟨hk.differentiableAt,by rw [hk.deriv,Real.norm_eq_abs]; exact h₂⟩
  have h := (convex_Icc (0:ℝ) (gap x₀ x₁)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2)
    (left_mem_Icc.mpr he.le) (right_mem_Icc.mpr he.le)
  have hh : move x₁ u 0 = x₁ := by simp [move]
  simpa only [f,he',hh,Real.norm_eq_abs,sub_zero,abs_of_pos he] using h

end Corner.Pulse
