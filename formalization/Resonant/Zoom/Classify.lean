module
public import Resonant.Zoom.Tangential
public import Resonant.Inverse.ForcedDecay

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma root_laws (hk : 0 < κ) :
    0 < κ^(1/3:ℝ) ∧ (κ^(1/3:ℝ))^2 = κ^(2/3:ℝ) ∧ (κ^(1/3:ℝ))^3 = κ := by
  refine ⟨Real.rpow_pos_of_pos hk _,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hk.le]; congr 1; norm_num
  · rw [← Real.rpow_mul_natCast hk.le]; norm_num

lemma Entire.undilate (h : Entire (ρ^3) C W) (hr : 0 < ρ) (hc : 0 < C) :
    Matched (fun s => ρ⁻¹^2 * W (ρ⁻¹*s)) := by
  have hs : ContDiff ℝ 2 W := h.1.of_le (by simp)
  refine ⟨contDiff_const.mul (hs.comp (contDiff_const.mul contDiff_id)),fun s => ?_,
    ρ⁻¹^2*C,by positivity,fun s => ?_⟩
  · rw [iteratedDeriv_const_mul_field (ρ⁻¹^2) (fun t => W (ρ⁻¹*t)),
      iteratedDeriv_comp_const_mul hs]
    have he := h.2.1 (ρ⁻¹*s)
    calc
      _ = ρ⁻¹^4 * (-(iteratedDeriv 2 W (ρ⁻¹*s)) + (W (ρ⁻¹*s))^2) := by ring
      _ = s^2 := by rw [he]; field_simp
  · have hb := mul_le_mul_of_nonneg_left (h.2.2 (ρ⁻¹*s)) (sq_nonneg ρ⁻¹)
    rw [← abs_of_nonneg (sq_nonneg ρ⁻¹),← abs_mul,abs_of_nonneg (sq_nonneg ρ⁻¹),mul_sub] at hb
    have he : ρ⁻¹^2 * |ρ^3*(ρ⁻¹*s)| = |s| := by
      rw [abs_mul,abs_mul,abs_of_pos (pow_pos hr _),abs_of_pos (inv_pos.mpr hr)]
      field_simp
    rwa [he] at hb

lemma Entire.classify (h : Entire κ C W) (hv : Calibrated v) (hk : 0 < κ) (hc : 0 < C) :
    (W 0 < 0 ∧ ∀ s, W s = κ^(2/3:ℝ) * v.lower (κ^(1/3:ℝ)*s)) ∨
    (0 < W 0 ∧ ∀ s, W s = κ^(2/3:ℝ) * v.upper (κ^(1/3:ℝ)*s)) := by
  let r := κ^(1/3:ℝ)
  obtain ⟨hr,hs,he⟩ := root_laws hk
  have ht := ((hv.laws.2.1 _).mp ((show Entire (r^3) C W by rwa [show r^3 = κ from he]).undilate hr hc))
  have eq (V : Line) (hh : (fun s => r⁻¹^2 * W (r⁻¹*s)) = V) (s : ℝ) :
      W s = κ^(2/3:ℝ) * V (r*s) := by
    rw [← hh,← hs]
    change W s = r^2*(r⁻¹^2*W (r⁻¹*(r*s)))
    rw [inv_mul_cancel_left₀ (show r ≠ 0 from hr.ne'),inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero 2 (show r ≠ 0 from hr.ne'))]
  rcases ht with ht|ht
  · refine Or.inl ⟨?_,eq _ ht⟩
    rw [eq _ ht, mul_zero]
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hk _) hv.lower_zero
  · refine Or.inr ⟨?_,eq _ ht⟩
    rw [eq _ ht,mul_zero]
    exact mul_pos (Real.rpow_pos_of_pos hk _) hv.2.2.2.1

lemma View.central (V : View U d a h y) (hd : Geometry d)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i)) :
    limF U (state d a h A) 0 ≠ 0 := by
  obtain ⟨v,hv⟩ := normalProfiles
  have hb := hm.exists.choose_spec.2.1
  have he := (V.entire hd ho hm).classify hv.1 (hd.positive _ V.base) hb
  rcases he with he|he
  · simpa [trace] using he.1.ne
  · simpa [trace] using he.1.ne'

end Corner.Zoom

