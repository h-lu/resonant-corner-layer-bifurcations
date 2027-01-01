module
public import Resonant.OneSided.Sign

@[expose] public noncomputable section
namespace Corner.OneSided
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {x y z w : E N} {D : Set (E N)} {f g φ : Field N}
  {i j n M : ℕ} {a b c h r s t R C ε : ℝ} {v : Normal} {U : Family N}
  {ι : Type} {l : Filter ι} {𝓕 : Ultrafilter ι} {e H : ι → ℝ}
  {b₀ X : ι → E N} {ψ : ι → Field N}


open Concentration

def Patch (d : Data N) (D : Set (E N)) (U : Family N) (r h : ℝ) (φ : Field N) :=
  ∃ z : E N, ∃ c : ℝ, |c| = 1 ∧ ∀ x ∈ closedBall z (h^2),
    x ∈ d.Ω ∩ d.tube D (Ioo 0 r) ∧ h^2 ≤ c * product d U h φ x

lemma offset_near (hh : 0 < h) (hx : x ∈ closedBall (y+h • z) (h^2)) :
    Concentration.offset h y x ∈ closedBall z h := by
  rw [mem_closedBall,dist_eq_norm] at hx ⊢
  rw [sq] at hx
  apply le_of_mul_le_mul_left _ hh
  rw [← show ‖h‖ = h from Real.norm_of_nonneg hh.le,← norm_smul,smul_sub,
    Concentration.offset,Real.norm_of_nonneg hh.le,smul_inv_smul₀ hh.ne',sub_sub]
  exact hx

lemma restore {u w : ℝ} (hh : 0 < h) (ha : h ≤ a) (hu : h ≤ |u|)
    (hv : b*u = |u|) (hw : a < c * (u⁻¹ * w)) :
    h^2 ≤ (b*c)*w := by
  have hn : u ≠ 0 := abs_pos.mp (hh.trans_le hu)
  refine (show h^2 ≤ |u| * a by rw [sq]; exact mul_le_mul hu ha hh.le (abs_nonneg _)).trans
    ((mul_lt_mul_of_pos_left hw (hh.trans_le hu)).le.trans_eq ?_)
  rw [← hv]
  field_simp

lemma Focus.patch (P : Focus 𝓕 d v D U b₀ X H e ψ y w) (hr : 0 < r) :
    ∀ᶠ i in 𝓕, Patch d D U r (H i) (ψ i) := by
  obtain ⟨z,a,ha,c,hc,h⟩ := P.scaled_bound hr
  obtain ⟨I,hI,S,hS,hs⟩ := mem_prod_iff.mp h
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hS
  filter_upwards [P.view.pos,P.peak,hI,P.view.zero.eventually (Iic_mem_nhds hδ),
    P.view.zero.eventually (Iic_mem_nhds ha)] with i hh hp hi hd h₀
  obtain ⟨b,hb',he⟩ := polarity hp.nz
  refine ⟨b₀ i+H i • z,b*c,by rw [abs_mul,hb',hc,one_mul],fun x hx => ?_⟩
  have h₁ := hb (closedBall_subset_closedBall hd (offset_near hh hx))
  have h₂ := hs (show (i,Concentration.offset (H i) (b₀ i) x) ∈ I ×ˢ S from ⟨hi,h₁⟩)
  simp only [mem_ofPred_eq,position,back hh] at h₂
  exact ⟨h₂.1,restore hh h₀ hp.high he h₂.2⟩

theorem patches (hd : Geometry d) (hv : Calibrated v) (hD : Label d D)
    (hu : Reference v d D U) (hr : 0 < r) (hh : Tendsto H l (𝓝[>] 0)) (he : Tendsto e l (𝓝 0))
    (hm : ∀ᶠ i in l, Mode d (H i) (U (H i)) (e i) (ψ i)) :
    ∀ᶠ i in l, Patch d D U r (H i) (ψ i) := by
  by_contra! hn
  have := frequently_iff_neBot.mp hn
  let L := l ⊓ 𝓟 {i | ¬ Patch d D U r (H i) (ψ i)}
  let 𝓕 := Ultrafilter.of L
  have h : (𝓕 : Filter ι) ≤ l := (Ultrafilter.of_le L).trans inf_le_left
  have h' : ∀ᶠ i in 𝓕, ¬ Patch d D U r (H i) (ψ i) :=
    le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)
  obtain ⟨b₀,X,y,w,hf⟩ := focus hd hv hD hu (hh.mono_left h) (he.mono_left h) (hm.filter_mono h)
  obtain ⟨i,hi,hi'⟩ := (h'.and (hf.patch hr)).exists
  exact hi hi'

end Corner.OneSided
