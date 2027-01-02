module
public import Resonant.ShellRadial.Lift
public import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

@[expose] public noncomputable section
namespace Corner.ShellRadial
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 300000
variable {N l k n : ℕ} {v : Normal} {d e : Data N} {x y z : E N} {p q : Field N}
  {U R V : Family N} {a b c h r s t L A I : ℝ} {χ : Line} {H : ℕ → ℝ}
open Harmonic ShellPolar
variable {w : E N} {m i j : ℕ} {F G : Field N}

open Shell Physical
variable {f g u V₀ W₀ : Line} {ψ Y : Field N} {μ ν : ℝ}

abbrev measure (N : ℕ) := (area N).comap (Subtype.val : ↥(sphere N) → E N)

lemma weight_int (hN : 2 ≤ N) : Integrable (fun _ : ↥(sphere N) => (1:ℝ)) (measure N) :=
  (integrableOn_iff_comap_subtypeVal measurable).mp (Angular.integrable hN continuous_const)

variable {K : ℝ × E N → ℝ} {j : ℕ}

lemma average_smooth (hN : 2 ≤ N) (hr : ∀ y ∈ sphere N, ContDiffAt ℝ j K (r,y)) :
    ContDiffAt ℝ j (fun s => avg (fun y => K (s,y))) r := by
  let : CompactSpace ↥(sphere N) := isCompact_iff_compactSpace.mp compact
  let W := {p | ContDiffAt ℝ j K p}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ j K z from hz).eventually (by simp)
  have hx : ({r} : Set ℝ) ×ˢ sphere N ⊆ W := by
    rintro ⟨_,s⟩ ⟨rfl,hs⟩
    exact hr s hs
  obtain ⟨U,V,hu,_,hy,hv,he⟩ := generalized_tube_lemma isCompact_singleton compact ho hx
  have hf : ContDiffOn ℝ j K W := fun z hz =>
    (show ContDiffAt ℝ j K z from hz).contDiffWithinAt
  have hm := TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := j) (U := U)
    (weight_int hN) continuous_subtype_val ho hf (fun _ hz s => he ⟨hz,hv s.2⟩)
  apply ContDiffOn.contDiffAt (s := U) _ (hu.mem_nhds (hy rfl))
  apply hm.congr
  intro x _
  simp only [avg,← integral_subtype_comap measurable,one_smul,measure]

lemma average_deriv_zero (hN : 2 ≤ N) (hr : ∀ y ∈ sphere N, ContDiffAt ℝ 1 K (r,y))
    (hz : ∀ y ∈ sphere N, HasDerivAt (fun s => K (s,y)) 0 r) :
    deriv (fun s => avg (fun y => K (s,y))) r = 0 := by
  let : CompactSpace ↥(sphere N) := isCompact_iff_compactSpace.mp compact
  let W := {p | ContDiffAt ℝ 1 K p}
  have ho : IsOpen W := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 1 K z from hz).eventually (by simp)
  have hf : ContDiffOn ℝ 1 K W := fun z hz =>
    (show ContDiffAt ℝ 1 K z from hz).contDiffWithinAt
  have h := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn
    (weight_int hN) continuous_subtype_val ho hf (x₀ := r) (fun y => hr y.val y.property)
  have he (y : ↥(sphere N)) : fderiv ℝ (fun s => K (s,y.val)) r = 0 := by
    rw [(hz y.val y.property).hasFDerivAt.fderiv]
    simp
  have ha := h.hasDerivAt.deriv
  simp only [one_smul,he,integral_zero,zero_apply] at ha
  simpa only [avg,← integral_subtype_comap measurable,measure] using ha


end Corner.ShellRadial
