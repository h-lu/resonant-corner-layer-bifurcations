module
public import Resonant.OpTime.Matrix

@[expose] public noncomputable section
namespace Corner.OpTime
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip
variable {p : Plane} {i₀ j₀ : Axis}


lemma neighborhood (hm : ModelSmooth M) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 h, Regular M t := by
  obtain ⟨ε,hε,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (regular hm)
  filter_upwards [Ioo_mem_nhdsGT hε] with h he
  exact (isOpen_Ioo.eventually_mem he).mono fun _ ht => hh ht

lemma local_correction (hd : ∀ᶠ t in 𝓝 h, Regular M t) (S : Scale) (i j : Axis) :
    Local (fun t => correction S M t i j) (2*(Rlog h + 1)) h := by
  have hh := hd.self_of_nhds.hp
  filter_upwards [hd,(log_smooth hh).continuousAt.eventually (Iic_mem_nhds (lt_add_one _))]
    with t ht hb
  refine ⟨fun p => ht.corrected_at S p i j,(ht.corrected S i j).per,fun p hp =>
    (ht.corrected S i j).off p (not_le_of_gt ?_)⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) hp

lemma central_smooth (S : Scale) (M : Cylinder) : ContDiff ℝ ∞ (central S M) := by
  have ht : ContDiff ℝ ∞ (fun h : ℝ => (((h*M.ρ)^2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_id.mul contDiff_const).pow 2)
  exact ((contDiff_const.add ((Orbit.smooth_span (E := Op S)
    (square (X S.A))).comp ht)).add contDiff_const).add contDiff_const

lemma patch_smooth (hd : ∀ᶠ t in 𝓝 h, Regular M t) (S : Scale) :
    ContDiffAt ℝ ∞ (patch S M) h := by
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (local_correction hd S i j).entry S i j

lemma smooth (hd : ∀ᶠ t in 𝓝 h, Regular M t) (S : Scale) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun t => operator S M t m) h := by
  have ht : ContDiff ℝ ∞ (fun h : ℝ => (((h*m)^2:ℝ):ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_id.mul contDiff_const).pow 2)
  exact ((central_smooth S M).contDiffAt.add (patch_smooth hd S)).add
    ((Orbit.smooth_span (E := Op S) (base S)).comp ht).contDiffAt

end Corner.OpTime
