module
public import Proofs.Spectrum.Gap

/-! Lemma 2.2 with the exact R2 normalization. The six pieces of line data
are fixed jointly before choosing any pulse, periodic family, or stress data. -/
public noncomputable section
namespace Tangential
open Set MeasureTheory Filter
open scoped ContDiff Topology

theorem exists_lines :
    ∃ (V U : Line) (a μ : ℝ) (φ φplus : Line),
      ∀ (Q : Field) (W : ℝ → Field) (B₂ : ℝ) (L k : Line),
        Cells.Lines ⟨V,U,a,μ,φ,φplus,Q,W,B₂,L,k⟩ := by
  obtain ⟨V,hV,hb⟩ := upper_exists
  obtain ⟨w,hw,he,_⟩ := lower_exists hV hb
  obtain ⟨μ,φplus,hμ,hplus⟩ := hV.spectrum
  obtain ⟨a,φ,ha,hminus⟩ := hw.spectrum hV
  refine ⟨V,V-w,a,μ,φ,φplus,fun _ _ _ _ _ => ?_⟩
  simp only [Cells.Lines, Cells.w₀,sub_sub_cancel]
  exact ⟨hV.matched,hw.matched hV,hw.classify hV,hV.smooth,(hw.matched hV).smooth,
    fun s => ⟨hV.above s,sub_lt_self _ (hw.pos s),hV.even s,by simp [hV.even,he]⟩,
    hw.lower_neg hV,fun s hs => ⟨hV.increasing s hs, hw.lower_deriv hV s hs⟩,
    hw.positive_lift_iff hV,ha,hμ,hminus,hplus⟩

namespace Cells.Lines
variable {c : Cells} (hc : c.Lines)
include hc

theorem matched_iff (W : Field) : Matched (c.U W) ↔ W = 0 ∨ PositiveCell c.upper W :=
  hc.1.reduction (fun s => (hc.isUpper.pos s).le) _

lemma v₀_pos : 0 < c.v₀ := mul_pos (by norm_num) (hc.isUpper.pos 0)

lemma a_pos : 0 < c.a := hc.2.2.2.2.2.2.2.2.2.1

lemma mu_pos : 0 < c.μ := hc.2.2.2.2.2.2.2.2.2.2.1

lemma upper_spectrum : LineSpectrum c.upper (c.μ^2) c.φplus :=
  hc.2.2.2.2.2.2.2.2.2.2.2.2

lemma lower_spectrum : LineSpectrum c.lower (-c.a) c.φ :=
  hc.2.2.2.2.2.2.2.2.2.2.2.1

lemma kStar_pos : 0 < c.kStar := Real.sqrt_pos.mpr hc.a_pos

lemma LStar_pos : 0 < c.LStar :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) hc.kStar_pos

lemma uniform_value (B b : ℝ) (hB : 0 < B) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ W, PositiveCell c.upper W → Uniform univ W B →
      ∀ x, |mixed W 0 0 x| ≤ C * Real.exp (-b * |x.1|) := by
  simpa [mixed] using hc.isUpper.uniform_decay hB hb

end Cells.Lines
end Tangential

