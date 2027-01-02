module
public import Resonant.OneSided.Collar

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


open Zoom Concentration
def product (d : Data N) (U : Family N) (h : ℝ) (φ : Field N) (x : E N) :=
  Z d U h x * φ x

lemma polarity (ha : a ≠ 0) : ∃ b : ℝ, |b| = 1 ∧ b*a = |a| := by
  rcases lt_or_gt_of_ne ha with h|h
  · exact ⟨-1,by simp,by rw [abs_of_neg h,neg_one_mul]⟩
  exact ⟨1,by simp,by rw [abs_of_pos h,one_mul]⟩

open Zoom Concentration
namespace Focus
variable (P : Focus 𝓕 d v D U b₀ X H e ψ y w)
include P

lemma near (hr : 0 < r) :
    ∃ z, limF 𝓕 (state d b₀ H (U ∘ H)) z ≠ 0 ∧ limF 𝓕 (magnify b₀ X H ψ) z ≠ 0 ∧
    ∀ᶠ p in (𝓕 : Filter ι) ×ˢ 𝓝 z, position b₀ H p ∈ d.Ω ∩ d.tube D (Ioo 0 r) := by
  have hj := P.view.ref_jets P.geom P.ref
  have hv := P.view.reference_trace P.geom P.ref hj 0
  rw [trace,zero_smul] at hv
  have hn := (W_sign P.geom P.normal P.label P.view.base).1 P.site
  rw [← hv] at hn
  have ht : Tendsto (fun t : ℝ => t • d.normal y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt (s := Ioi 0)).tendsto.smul_const
      (d.normal y)
  obtain ⟨s,hs,he⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually (hj.cts.continuousAt.eventually (gt_mem_nhds hn)))).exists
  obtain ⟨I,hI,S,hS,h⟩ := mem_prod_iff.mp (P.sided hs hr)
  obtain ⟨T,hT,ho,hm⟩ := _root_.mem_nhds_iff.mp
    (inter_mem hS (hj.cts.continuousAt.eventually (gt_mem_nhds he)))
  obtain ⟨z,hz,hz'⟩ := P.detect ho ⟨_,hm⟩
  refine ⟨z,(show limF 𝓕 (state d b₀ H (U ∘ H)) z < 0 from (hT hz).2).ne,hz',?_⟩
  exact mem_prod_iff.mpr ⟨I,hI,T,ho.mem_nhds hz,fun p hp => h ⟨hp.1,(hT hp.2).1⟩⟩

lemma scaled_bound (hr : 0 < r) :
    ∃ z, ∃ a > 0, ∃ c : ℝ, |c| = 1 ∧ ∀ᶠ p in (𝓕 : Filter ι) ×ˢ 𝓝 z,
      position b₀ H p ∈ d.Ω ∩ d.tube D (Ioo 0 r) ∧
        a < c * ((ψ p.1 (X p.1))⁻¹ * product d U (H p.1) (ψ p.1) (position b₀ H p)) := by
  obtain ⟨z,hz,hz',ht⟩ := P.near hr
  have h₀ := mul_ne_zero (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hz) hz'
  obtain ⟨c,hc,he⟩ := polarity h₀
  obtain ⟨a,ha,ha'⟩ := exists_between (abs_pos.mpr h₀)
  rw [← he] at ha'
  have h₁ := (P.view.ref_jets P.geom P.ref).tend (tendsto_fst (g := 𝓝 z)) tendsto_snd
  have h₂ := P.jets.tend (tendsto_fst (g := 𝓝 z)) tendsto_snd
  have hl := ((h₁.const_mul 2).mul h₂).const_mul c
  refine ⟨z,a,ha,c,hc,?_⟩
  filter_upwards [ht,hl.eventually (lt_mem_nhds ha')] with p hp h
  refine ⟨hp,?_⟩
  simp only [state,magnify,Zoom.sample,zoom,product,position,Function.comp_apply,Pi.sub_apply,Z,
    div_eq_mul_inv] at h ⊢
  convert h using 1
  ring

end Focus

end Corner.OneSided
