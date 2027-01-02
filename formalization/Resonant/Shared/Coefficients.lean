module
public import Resonant.Shared.Pair

@[expose] public noncomputable section
namespace Corner.Shared
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside Zoom Locality Flatten
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 420000
variable {N : ℕ} {d e : Data N} {x y z : E N} {D S T : Set (E N)} {U V : Family N}
  {v : Normal} {A B : Coeff N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}

namespace Pair
variable (p : Pair v d e D S T U V)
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

lemma limiting_equation (hA : Expansion v d S U A) (hB : Expansion v e T V B)
    (h : Until D A B k) (hy : y ∈ D) (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    (∀ᶠ i in l, ContDiffAt ℝ 2 (difference d e U V k y (τ i)) (X i)) ∧
      Tendsto (fun i => Lap (difference d e U V k y (τ i)) (X i)) l
        (𝓝 (2*W₀ v d S y (height (d.normal y) x) * (A k y - B k y) (height (d.normal y) x))) := by
  have he := (near_surface p.left (p.label.1 hy) hh hx).and
    (near_surface p.right (p.label'.1 hy) hh hx)
  have ht := (he.and ((hh.eventually (smoothN p.ref.1)).and ((hh.eventually (smoothN p.ref'.1)).and
    (hh.eventually eventually_mem_nhdsWithin)))).mono fun _ hi =>
      difference_eq p.left p.right k hi.2.2.2 hi.1.1 hi.1.2 hi.2.1.2 hi.2.2.1.2
  have h₁ := state_limit p.left p.first (p.in_first hy) p.ref hh hx
  have h₂ := state_limit p.right p.second (p.in_second hy) p.ref' hh hx
  rw [← p.leading hy,← (normals p.gap hy).2] at h₂
  have hf := ((h₁.add h₂).mul (p.expansion hA hB h hy hh hx)).sub (p.rem_zero hy hh hx k)
  rw [sub_zero,← two_mul] at hf
  exact ⟨ht.mono fun _ hi => hi.1,hf.congr' (ht.mono fun _ hi => hi.2.symm)⟩

lemma ode (hA : Expansion v d S U A) (hB : Expansion v e T V B)
    (h : Until D A B k) (hy : y ∈ D) (s : ℝ) :
    iteratedDeriv 2 (A k y - B k y) s = 2*W₀ v d S y s * (A k y - B k y) s := by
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
    2 * W₀ v d S y (height ν (s • ν)) * (A k y - B k y) (height ν (s • ν)) at hl
  rwa [line_lap hg hn,map_smul,height_one hn,smul_eq_mul,mul_one] at hl
theorem coefficients (hv : Calibrated v)
    (hA : Expansion v d S U A) (hB : Expansion v e T V B) :
    ∀ k, ∀ y ∈ D, A k y = B k y := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy
    have h := p.label.1 hy
    obtain ⟨h₁,h₂⟩ := order_bound hA h k
    obtain ⟨h₃,h₄⟩ := order_bound hB (p.label'.1 hy) k
    obtain ⟨hr,hr',_⟩ := root_laws (p.left.positive y h)
    let W := NormalODE.scaled v.lower (d.κ y ^ (1/3:ℝ))
    have he : W₀ v d S y = W := by
      rw [W_value p.left p.first h,ite_eq_left (p.in_first hy),← hr']
      rfl
    refine NormalODE.solve_tilt hr hv.lower hv.no_zero (f := Corner.A W (B k y))
      h₁ h₂ (fun s => ?_) h₃ h₄ (fun _ => rfl)
    apply sub_eq_zero.mp
    change Corner.A W (A k y) s - Corner.A W (B k y) s = 0
    rw [← A_sub W h₁ h₃,Corner.A,p.ode hA hB ih hy,he,neg_add_cancel]
lemma cancel (hv : Calibrated v) (hA : Expansion v d S U A) (hB : Expansion v e T V B)
    (hy : y ∈ D) (k : ℕ) (h s : ℝ) :
    Z d U h (d.atR y (h*s)) - Z e V h (d.atR y (h*s)) =
      jetError d U A k h y s - jetError e V B k h y s := by
  have he : (∑ j ∈ Finset.range (k+1), h^j * A j y s) =
      ∑ j ∈ Finset.range (k+1), h^j * B j y s :=
    Finset.sum_congr rfl fun j _ => by rw [p.coefficients hv hA hB j _ hy]
  rw [jetError,jetError,he,p.atR hy,sub_sub_sub_cancel_right]


end Pair

lemma same (hd : Geometry d) (hD : Label d D)
    (hS : Label d S) (hT : Label d T) (hs : D ⊆ S) (ht : D ⊆ T)
    (hu : Reference v d S U) (hw : Reference v d T V) : Pair v d d D S T U V :=
  ⟨hd,hd,hD,hD,fun _ _ _ => rfl,fun _ _ _ => rfl,hS,hT,hs,ht,hu,hw⟩

end Corner.Shared
