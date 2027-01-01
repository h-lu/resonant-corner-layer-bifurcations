module
public import Resonant.Zoom.Kernel

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped Classical ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}

variable {v : Normal} {κ C ρ : ℝ} {W : Line} {D' : Set (E N)} {R : Family N}



lemma vanish {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {p : ι → X} {z : X} {m : ι → X → Y}
    (hr : ∀ᶠ i in l, ContDiffAt ℝ ∞ (m i) (p i))
    (hj : ∀ j : ℕ, Tendsto (fun i => ‖iteratedFDeriv ℝ j (m i) (p i)‖) l (𝓝 0))
    (n : ℕ) : Germ l p z n m (fun _ => 0) := by
  have hv : Tendsto (fun i => m i (p i)) l (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
    (by simpa only [norm_iteratedFDeriv_zero] using hj 0)
  induction n generalizing Y with
  | zero => exact ⟨hr,contDiffAt_const,hv⟩
  | succ n ih =>
    refine ⟨hr,contDiffAt_const,hv,?_⟩
    have hh := ih (m := fun i => fderiv ℝ (m i))
      (hr.mono fun i hi => hi.fderiv_right (by simp))
      (fun j => by simp only [norm_iteratedFDeriv_fderiv]; exact hj (j+1))
    have ht : Tendsto (fun i => fderiv ℝ (m i) (p i)) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [norm_iteratedFDeriv_zero] using
          (show Tendsto (fun i => ‖iteratedFDeriv ℝ 0 (fderiv ℝ (m i)) (p i)‖) l (𝓝 0) by
            simp only [norm_iteratedFDeriv_fderiv]; exact hj 1))
    rw [show fderiv ℝ (fun _ : X => (0:Y)) = fun _ => 0 from funext fun x => by simp]
    exact (hh ht).jets

def remainder (W : Line) (s x : ℝ) : ℝ := W (s*x) - |s| * x

lemma remainder_jet (hW : ContDiff ℝ ∞ W) (hx : 0 < s) (ha : ρ ≠ 0) (j : ℕ) :
    iteratedDeriv j (remainder W ρ) s =
      ρ^j * iteratedDeriv j (fun t => W t - |t|) (ρ*s) := by
  let f : Line := fun t => W t - (|ρ|/ρ)*t
  have he : remainder W ρ = fun x => f (ρ*x) := by
    funext x
    simp [remainder,f,← mul_assoc,div_mul_cancel₀ _ ha]
  have he' : (fun t => W t - |t|) =ᶠ[𝓝 (ρ*s)] f := by
    rcases lt_or_gt_of_ne ha with h|h
    · filter_upwards [Iio_mem_nhds (mul_neg_of_neg_of_pos h hx)] with z hz
      simp [f,abs_of_neg (show z < 0 from hz),abs_of_neg h,neg_div,div_self ha]
    · filter_upwards [Ioi_mem_nhds (mul_pos h hx)] with z hz
      simp [f,abs_of_pos (show 0 < z from hz),abs_of_pos h,div_self ha]
  have hs : ContDiff ℝ j f := (hW.of_le (by simp)).sub (contDiff_const.mul contDiff_id)
  rw [he,iteratedDeriv_comp_const_mul hs,he'.iteratedDeriv_eq]

lemma escape_jet (hW : ContDiff ℝ ∞ W) (hT : Tail (fun t => W t - |t|))
    (he : Tendsto (fun i => |c i|) l atTop) (hr : Tendsto r l (𝓝 s)) (hp : 0 < s)
    (j : ℕ) : Tendsto (fun i => ‖iteratedFDeriv ℝ j (remainder W (c i)) (r i)‖) l (𝓝 0) := by
  obtain ⟨C,hC,R,hR,hb⟩ := hT j (2/s) (by positivity)
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp he).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hr.eventually (Ioi_mem_nhds (half_lt_self hp)),he.eventually
    (eventually_gt_atTop (R/(s/2)))] with i hi hk
  have hs : s/2 < r i := hi
  have hh := (div_lt_iff₀ (half_pos hp)).mp hk
  have hc : 0 < |c i| := (by positivity : 0 < R/(s/2)).trans hk
  have hr' := (half_pos hp).trans hs
  have ht : R < |c i*r i| := by rw [abs_mul,abs_of_pos hr']; nlinarith
  have hle : -(2/s)*|c i*r i| ≤ -|c i| := by
    rw [abs_mul,abs_of_pos hr',neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,le_div_iff₀ hp]
    nlinarith
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs,
    remainder_jet hW hr' (abs_pos.mp hc),abs_mul,abs_pow]
  dsimp only [Function.comp_apply]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left ((hb _ ht).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hle) hC.le)) (pow_nonneg hc.le _)



lemma limit_remainder (hW : ContDiff ℝ ∞ W) (hT : Tail (fun t => W t - |t|))
    (c : ι → ℝ) (hr : Tendsto r U (𝓝 s)) (hp : 0 < s) :
    ∃ f : Line, ∀ n, Germ U r s n (fun i => remainder W (c i)) f := by
  have hs (i) : ContDiffAt ℝ ∞ (remainder W (c i)) (r i) :=
    (hW.comp (contDiff_const.mul contDiff_id)).contDiffAt.sub (contDiffAt_const.mul contDiffAt_id)
  by_cases hl : Limited U c
  · obtain ⟨a,ha⟩ := hl.limit
    refine ⟨remainder W a,fun n => ?_⟩
    have hi : Germ U r s n (fun _ x => x) (fun x => x) := .id hr
    have hc := (Germ.const ha).smul hi
    have hw := hc.follow (Germ.fixed hc.val (m₀ := W) (Eventually.of_forall fun _ =>
      hW.contDiffAt) hW.contDiffAt)
    have hk := (Germ.const (ha.abs.neg)).smul hi
    unfold remainder
    simpa only [smul_eq_mul,neg_mul,← sub_eq_add_neg] using hw.add hk
  · exact ⟨_,vanish (Eventually.of_forall hs) (escape_jet hW hT (escape hl) hr hp)⟩

end Corner.Zoom

