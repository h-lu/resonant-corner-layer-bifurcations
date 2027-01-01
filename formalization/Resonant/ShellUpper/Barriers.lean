module
public import Resonant.MeanSpec.Low
public import Resonant.Outside.Stable

@[expose] public noncomputable section
namespace Corner.ShellUpper
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Physical Nonlinear Outside MeanZoom
variable {S : Set (Field N)} {D : Set (E N)} {Λ : Refs N} {u w f g : Field N}
  {B C m θ ε : ℝ} {M : ℕ}

lemma upper_of_floor (hd : Geometry d) (hu : Solves d h u) (ha : 0 < a)
    (hl : ∀ x ∈ d.closed, a ≤ u x - d.p x) : Corner.Upper d h u := by
  obtain ⟨b,hb⟩ := hd.compact.exists_bound_of_continuousOn
    ((classical_cont hu.2.1).sub (Barriers.mean_cont hd))
  have hh := hu.1
  have ht : Outside.Upper d h (a/h) ((|b|+1)/h) u := by
    refine ⟨hu,div_pos ha hh,by positivity,fun x hx => ?_,fun x hx => ?_⟩
    · rw [div_mul_cancel₀ _ hh.ne']; exact hl x hx
    have he : u x - d.p x ≤ b := (le_abs_self _).trans (hb x hx)
    refine he.trans ((le_trans (le_abs_self _) (le_add_of_nonneg_right zero_le_one)).trans ?_)
    conv_lhs => rw [← div_mul_cancel₀ (|b|+1) hh.ne']
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  exact ht.full hd

lemma translated (hu : ClassicalField d u) (t : ℝ) :
    ClassicalField d (fun x => u x + t) := by
  refine ⟨fun x hx => (hu.1 x hx).add contDiffAt_const,fun x hx n hn => ?_⟩
  rw [fderiv_add_const]
  exact hu.2 x hx n hn

lemma translated_F (hu : ClassicalField d u) (hx : x ∈ d.closed) (t : ℝ) :
    Corner.F d h (fun x => u x + t) x =
      Corner.F d h u x + t * (2 * (u x - d.p x) + t) := by
  have he : Lap (fun x => u x+t) x = Lap u x := by
    have ht : ContDiffAt ℝ 2 (fun _ : E N => t) x := contDiffAt_const
    have h := (hu.1 x hx).laplacian_add ht
    rw [InnerProductSpace.laplacian_const,Pi.zero_apply,add_zero] at h
    exact h
  unfold Corner.F
  rw [he]
  ring

lemma between (hd : Geometry d) (hh : 0 < h) (hu : ClassicalField d u)
    (ha : 0 < a) (he : 0 < ε) (hs : ε ≤ a)
    (hl : ∀ x ∈ d.closed, 2*a ≤ u x - d.p x)
    (hf : ∀ x ∈ d.closed, |Corner.F d h u x| ≤ ε*a) :
    ∃ w, Corner.Upper d h w ∧ SupLE d (w-u) ε := by
  obtain ⟨b,hb⟩ := hd.compact.exists_bound_of_continuousOn
    ((classical_cont (translated hu ε)).sub (Barriers.mean_cont hd))
  have ht : Barriers d h a (max a b) (fun x => u x + -ε) (fun x => u x + ε) := by
    refine ⟨hh,ha,le_max_left ..,translated hu _,translated hu _,fun x _ => by linarith,
      fun x hx => by linarith [hl x hx],fun x hx => ?_,fun x hx => ?_,fun x hx => ?_⟩
    · exact (le_abs_self _).trans ((hb x hx).trans (le_max_right ..))
    · rw [translated_F hu (subset_closure hx)]
      nlinarith [hl x (subset_closure hx),(abs_le.mp (hf x (subset_closure hx))).2]
    rw [translated_F hu (subset_closure hx)]
    nlinarith [hl x (subset_closure hx),(abs_le.mp (hf x (subset_closure hx))).1]
  obtain ⟨w,hw,hb'⟩ := ht.solution hd
  refine ⟨w,upper_of_floor hd hw ha (fun x hx => (ht.floor x hx).trans
    (sub_le_sub (hb' x hx).1 le_rfl)),fun x hx => ?_⟩
  obtain ⟨hl,hu⟩ := hb' x hx
  rw [Pi.sub_apply,abs_le]
  constructor <;> linarith

end Corner.ShellUpper
