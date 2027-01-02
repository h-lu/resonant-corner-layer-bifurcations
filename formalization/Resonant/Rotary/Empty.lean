module
public import Resonant.Rotary.Positive
public import Resonant.FlatChoice.Select

@[expose] public noncomputable section
namespace Corner.Rotary
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open PairAxes (Axes standard)
variable {k j n m : ℕ} {x y z : E (k+1+j)} {a b c : E (k+1)} {e w : E (j+1)}
  {p q : Field (k+1)} {d : Data (k+1)} {D : Set (E (k+1))}
  {r s t h R : ℝ} {v : Normal}
open Rotation (ray dir)
variable {g : E (k+1+j) ≃ₗᵢ[ℝ] E (k+1+j)}
    {U Y : Family (k+1+j)} {u u' : Field (k+1+j)}
    {A : Data n} {f l : Field n} {a₀ b₀ : E n} {F : Set (E (k+1+j))}

lemma above {U : Family n} (hv : Calibrated v) (hd : Geometry A) (hr : Reference v A ∅ U) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, SupLE A (u - U h) (h^(3:ℝ)) → Above A u := by
  filter_upwards [Away.upper_bound hd hv hr one_pos, Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)]
    with h hh ht u hu x hx
  have he := hh x hx
  rw [Real.rpow_one,Z,lt_div_iff₀ ht.1] at he
  have hl := (abs_le.mp (hu x hx)).1
  rw [Pi.sub_apply,show (3:ℝ) = (3:ℕ) by norm_num,Real.rpow_natCast] at hl
  linarith only [hl,he,mul_lt_mul_of_pos_right ht.2 (sq_pos_of_pos ht.1)]

theorem empty (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d)
    (ha : Geometry (rotated d j r)) (hr : Reference v (rotated d j r) ∅ U) :
    ∃ Y, FlatChoice.Chosen (rotated d j r) U Y ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Fixed d j r (Y h) := by
  have hl : Label (rotated d j r) ∅ := ⟨empty_subset _,by simp⟩
  obtain ⟨Y,_,hy,hb⟩ := Away.gap_branch ha hv hl hr one_pos
  have hg := Away.upper_gap ha hv hr one_pos
  refine ⟨Y,⟨?_,fun K => ?_⟩,?_⟩
  · filter_upwards [hy,hg] with h hi hh using ⟨(hi hh).1.1,(hi hh).1.2.1⟩
  · filter_upwards [hb K,hg] with h hi hh using hi hh
  filter_upwards [hy,hb 3,hg,above hv ha hr] with h hi he hh hu
  exact fixed hd hp ha (hi hh).1.2.1 (hu _ (he hh))

lemma empty_select (hv : Calibrated v) (hd : Geometry d) (hp : HalfSpace d)
    (ha : Geometry (rotated d j r)) (hr : Reference v (rotated d j r) ∅ U) :
    ∃ Y, Select v (rotated d j r) ∅ U Y ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), Fixed d j r (Y h) := by
  obtain ⟨Y,hc,hf⟩ := empty hv hd hp ha hr
  exact ⟨Y,hc.select hv ha ⟨empty_subset _,by simp⟩ hr
    (fun he => (Set.not_nonempty_empty he).elim),hf⟩

end Corner.Rotary
