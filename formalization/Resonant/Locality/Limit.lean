module
public import Resonant.Locality.Equation
public import Resonant.Locality.Stability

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

namespace Linked
variable (p : Linked v d e D U V)
include p

lemma rem_zero (hy : y ∈ D) (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) (k : ℕ) :
    Tendsto (fun i => remainder d e U V k (τ i) (y+τ i • X i)) l (𝓝 0) := by
  have h := p.label.1 hy
  have h' := p.label'.1 hy
  have h₁ := p.left.gap_smooth _ h.1
  have h₂ := p.right.gap_smooth _ h'.1
  have hq := (high_order h₁ h₂ p.gap hy hh hx (k+2)).mul
    ((h₁.continuousAt.add h₂.continuousAt).tendsto.comp (move hh hx y))
  have hp := (hh.mono_right nhdsWithin_le_nhds).mul (high_order
    (lap_inf (p.left.mean_smooth _ h.1)) (lap_inf (p.right.mean_smooth _ h'.1))
    p.mean hy hh hx k)
  have he := (flat_error p.left h p.ref hh hx k).sub (flat_error p.right h' p.ref' hh hx k)
  simpa only [zero_mul,zero_add,sub_zero] using! ((hq.add hp).add he)

lemma limiting_equation (hA : Expansion v d D U A) (hB : Expansion v e D V B)
    (h : Until D A B k) (hy : y ∈ D) (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    (∀ᶠ i in l, ContDiffAt ℝ 2 (difference d e U V k y (τ i)) (X i)) ∧
      Tendsto (fun i => Lap (difference d e U V k y (τ i)) (X i)) l
        (𝓝 (2*W₀ v d D y (height (d.normal y) x) * (A k y - B k y) (height (d.normal y) x))) := by
  have he := (near_surface p.left (p.label.1 hy) hh hx).and
    (near_surface p.right (p.label'.1 hy) hh hx)
  have ht := (he.and ((hh.eventually (smoothN p.ref.1)).and ((hh.eventually (smoothN p.ref'.1)).and
    (hh.eventually eventually_mem_nhdsWithin)))).mono fun _ hi =>
      difference_eq p.left p.right k hi.2.2.2 hi.1.1 hi.1.2 hi.2.1.2 hi.2.2.1.2
  have h₁ := state_limit p.left p.label hy p.ref hh hx
  have h₂ := state_limit p.right p.label' hy p.ref' hh hx
  rw [← p.leading hy,← (normals p.gap hy).2] at h₂
  have hf := ((h₁.add h₂).mul (p.expansion hA hB h hy hh hx)).sub (p.rem_zero hy hh hx k)
  rw [sub_zero,← two_mul] at hf
  exact ⟨ht.mono fun _ hi => hi.1,hf.congr' (ht.mono fun _ hi => hi.2.symm)⟩

lemma ode (hA : Expansion v d D U A) (hB : Expansion v e D V B)
    (h : Until D A B k) (hy : y ∈ D) (s : ℝ) :
    iteratedDeriv 2 (A k y - B k y) s = 2*W₀ v d D y s * (A k y - B k y) s := by
  have hg : ContDiff ℝ 2 (A k y - B k y) := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    exact (((hA.2.1 k y (p.label.1 hy) z).sub
      (hB.2.1 k y (p.label'.1 hy) z)).comp (f := fun t => (y,t)) z
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  let ν := d.normal y
  let z := s • ν
  have hn : ‖ν‖ = 1 := normal_norm p.left (p.label.1 hy)
  have ht := p.limiting_equation hA hB h hy
    (tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝 z)) tendsto_snd
  have hl := lap_limit (F := difference d e U V k y) (hf := hg.comp (height ν).contDiff)
    (fun _ => p.expansion hA hB h hy tendsto_fst tendsto_snd) ht.1 ht.2
  change Lap (fun x => (A k y - B k y) (height ν x)) (s • ν) =
    2 * W₀ v d D y (height ν (s • ν)) * (A k y - B k y) (height ν (s • ν)) at hl
  rwa [line_lap hg hn,map_smul,height_one hn,smul_eq_mul,mul_one] at hl
end Linked
end Corner.Locality
