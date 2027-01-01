module
public import Resonant.Locality.Taylor
public import Resonant.Zoom.Components
public import Resonant.Reference.Distance

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Zoom
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {x y z : E N} {D Ω : Set (E N)} {U V : Family N}
  {v : Normal} {u w f g : Field N} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι}

open Flatten
variable {τ : ι → ℝ} {X : ι → E N} {Y : ι → E N} {σ : ι → ℝ}

lemma ray (hd : Geometry d) (hD : Label d D) (hy : y ∈ D)
    (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    ∃ Y : ι → E N, ∃ σ : ι → ℝ, Tendsto Y l (𝓝 y) ∧
      Tendsto σ l (𝓝 (height (d.normal y) x)) ∧
      ∀ᶠ i in l, Y i ∈ D ∧ y+τ i • X i = d.atR (Y i) (τ i*σ i) := by
  obtain ⟨T⟩ := collar hd
  have h := hD.1 hy
  have hr := T.near hd h
  have hρ := (T.local_info y hr.self_of_nhds).2.1
  have hπ := (T.local_info y hr.self_of_nhds).2.2.1
  have hc := (T.base hd h).2
  have hp : ∀ᶠ i in l, 0 < τ i := hh.eventually eventually_mem_nhdsWithin
  have ht : Tendsto (fun i => T.π (y + τ i • X i)) l (𝓝 y) :=
    by simpa only [Function.comp_def,hc] using hπ.continuousAt.tendsto.comp (move hh hx y)
  refine ⟨_,fun i => (τ i)⁻¹ * T.ρ (y + τ i • X i),ht,?_,?_⟩
  · have h₁ : Tendsto (fun i => τ i • X i) l (𝓝 0) := by
      simpa only [zero_smul] using (hh.mono_right nhdsWithin_le_nhds).smul hx
    have h₂ : Tendsto (fun i => (τ i)⁻¹ • (τ i • X i)) l (𝓝 x) :=
      hx.congr' (hp.mono fun _ hi => (inv_smul_smul₀ hi.ne' _).symm)
    have ht := ((hρ.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      (s := univ)).lim h₁ (Eventually.of_forall fun _ => trivial) h₂
    rw [← inner_gradient_left,RefBuild.normal_distance hd (T := T) hr.self_of_nhds,hc] at ht
    simpa only [smul_eq_mul,(T.base hd h).1,sub_zero,height_eq] using ht
  · filter_upwards [ht.eventually (same_component hd h),(move hh hx y).eventually hr,hp]
      with i hi hu hτ
    have hg := T.local_info _ hu
    exact ⟨hD.2 _ hy (hi hg.2.2.2.1),by rw [mul_inv_cancel_left₀ hτ.ne']; exact hg.2.2.2.2.1⟩
end Corner.Locality
