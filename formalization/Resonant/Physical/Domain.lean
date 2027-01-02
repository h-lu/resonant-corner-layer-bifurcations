module
public import Resonant.Physical.Implicit
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff

/-! The smooth defining functions of the frozen geometry supply local
Lipschitz charts for the actual physical open set. -/
@[expose] public noncomputable section
namespace Corner
open MeasureTheory Filter Set Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N n : ℕ} {d : Data N}

namespace Geometry
variable (hd : Geometry d)
include hd

lemma dim : 2 ≤ N := hd.1
lemma nontrivialDim : 1 ≤ N := le_trans (by decide : 1 ≤ 2) hd.dim
lemma domain : Domain d.Ω := hd.2.1
lemma isOpen : IsOpen d.Ω := hd.domain.1
lemma bounded : Bornology.IsBounded d.Ω := hd.domain.2.1
lemma connected : IsConnected d.Ω := hd.domain.2.2.1
lemma interior_nonempty : d.Ω.Nonempty := hd.connected.nonempty
lemma compact : IsCompact d.closed := hd.bounded.isCompact_closure
lemma mean_smooth : Smooth d.closed d.p := hd.2.2.1
lemma gap_smooth : Smooth d.closed d.q := hd.2.2.2.1
lemma surface_nonempty : d.surface.Nonempty := hd.2.2.2.2.1
lemma surface_compact : IsCompact d.surface := hd.2.2.2.2.2.1
lemma surface_subset : d.surface ⊆ d.Ω := hd.2.2.2.2.2.2.1
lemma positive : ∀ y ∈ d.surface, 0 < d.κ y := hd.2.2.2.2.2.2.2.1
lemma tube : Tubular d := hd.2.2.2.2.2.2.2.2

end Geometry

abbrev Geometry.openSet (hd : Geometry d) : Opens (E N) := ⟨d.Ω,hd.isOpen⟩

namespace Physical
open TauCeti

lemma small_cylinder {S : Set (Model n)} (h : S ∈ 𝓝 0) :
    ∃ r > 0, normalCylinder r r ⊆ S := by
  obtain ⟨a,ha,hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨a/2,half_pos ha,fun z hz => hsub ?_⟩
  rw [mem_ball,dist_zero_right]
  have hsq := WithLp.prod_norm_sq_eq_of_L2 z
  rw [Real.norm_eq_abs,sq_abs] at hsq
  rw [mem_normalCylinder] at hz
  nlinarith [norm_nonneg z.snd,mul_pos (sub_pos.mpr hz.2.1) (sub_pos.mpr hz.1)]

lemma chart (e : E N ≃ₗᵢ[ℝ] Model n) {Ω : Set (E N)} {x v : E N}
    (ho : Outward Ω x v) {L : ℝ≥0} (hl : 0 < L) :
    Ω.IsLipschitzDomainAtWith (E := E n) L x := by
  obtain ⟨A,φ,hA,_,hφ,hφ',h₀,hg⟩ := defining_graph e ho
  obtain ⟨r,hr,h⟩ := small_cylinder hg
  obtain ⟨ψ,b,_,_,_,hh⟩ := TauCeti.exists_isLipschitzChartWith_of_contDiffAt
    (Omega := Ω) (e := A) hr hr hφ (hφ'.of_le (by simp))
    (show ‖fderiv ℝ φ 0‖₊ < L by rwa [h₀,nnNorm_zero]) (fun _ hz => h hz)
  exact (isLipschitzDomainAtWith_iff ..).mpr ⟨A,ψ,r,b,hA,hh⟩

lemma lipschitz (hd : Geometry d) (e : E N ≃ₗᵢ[ℝ] Model n)
    {L : ℝ≥0} (hl : 0 < L) : (e '' d.Ω).IsLipschitzDomainWith L := by
  apply (isLipschitzDomainWith_image_iff e.toAffineIsometryEquiv).mpr
  refine ⟨hd.isOpen,fun x hx => ?_⟩
  obtain ⟨_,hv⟩ := hd.domain.2.2.2 x hx
  exact chart e hv hl

end Physical
end Corner
