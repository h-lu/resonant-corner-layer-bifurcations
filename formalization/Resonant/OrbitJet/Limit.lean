module
public import Resonant.OrbitJet.Action

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Outside Zoom Locality Flatten
variable {N i j k n : ℕ} {x y z : E N} {d : Data N} {D : Set (E N)}
  {f p : Field N} {U V : Family N} {W : Coeff N} {v : Normal}
  {a b c h t s r K : ℝ} {g : E N ≃ₗᵢ[ℝ] E N}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}

lemma leading_limit (hd : Geometry d) (hy : y ∈ d.surface)
    (hu : Reference v d D U) (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => stateAt d U (τ i) (y+τ i • X i)) l (𝓝 (W₀ v d D y (height (d.normal y) x))) := by
  obtain ⟨Y,σ,hY,hs,he⟩ := Locality.ray hd (full d) hy hh hx
  obtain ⟨A,hA⟩ := hu.2.2.2.1
  rw [← hA.1 y hy]
  apply (coefficient hA 0 hy hY hs (he.mono fun _ hi => hi.1) hh).congr'
  filter_upwards [he] with i hi
  simp only [hi.2,cutoff,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,div_one]

namespace Action
variable (H : Action d D g)
include H

lemma expansion (hd : Geometry d) (hy : y ∈ d.surface) (hw : Expansion v d D U W)
    (ih : ∀ i < k, ∀ z ∈ d.surface, W i z = W i (g z))
    (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => difference d d U (pull U g) k y (τ i) (X i)) l
      (𝓝 ((W k y - W k (g y)) (height (d.normal y) x))) := by
  obtain ⟨Y,σ,hY,hs,he⟩ := Locality.ray hd (full d) hy hh hx
  have hf := coefficient hw k hy hY hs (he.mono fun _ hi => hi.1) hh
  have hg := coefficient hw k (H.surface hy) ((g.continuous.tendsto y).comp hY) hs
    (he.mono fun _ hi => H.surface hi.1) hh
  apply (hf.sub hg).congr'
  filter_upwards [he] with i hi
  have ht : cutoff W k (τ i) (Y i) (σ i) = cutoff W k (τ i) (g (Y i)) (σ i) :=
    Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.mp hj) _ hi.1]
  dsimp only [Function.comp_apply]
  rw [difference,hi.2,H.state,H.move,ht,← sub_div,sub_sub_sub_cancel_right]

lemma limiting (hd : Geometry d) (hD : Label d D) (hy : y ∈ d.surface) (hu : Reference v d D U)
    (hw : Expansion v d D U W) (ih : ∀ i < k, ∀ z ∈ d.surface, W i z = W i (g z))
    (hh : Tendsto τ l (𝓝[>] 0)) (hx : Tendsto X l (𝓝 x)) :
    (∀ᶠ i in l, ContDiffAt ℝ 2 (difference d d U (pull U g) k y (τ i)) (X i)) ∧
      Tendsto (fun i => Lap (difference d d U (pull U g) k y (τ i)) (X i)) l
        (𝓝 (2*W₀ v d D y (height (d.normal y) x) * (W k y - W k (g y)) (height (d.normal y) x))) := by
  have he := (near_surface hd hy hh hx).and ((hh.eventually (smoothN hu.1)).and
    (hh.eventually eventually_mem_nhdsWithin))
  have ht := he.mono fun i hi => difference_eq (V := pull U g) hd hd k hi.2.2
    hi.1 hi.1 hi.2.1.2 (H.smooth hi.2.1.2)
  have hr : Tendsto (fun i => remainder d d U (pull U g) k (τ i) (y+τ i • X i)) l (𝓝 0) := by
    have hl := (flat_error hd hy hu hh hx k).sub
      (flat_error hd (H.surface hy) hu hh ((g.continuous.tendsto _).comp hx) k)
    simpa only [Locality.remainder,sub_self,zero_div,zero_mul,mul_zero,zero_add,H.res,map_add,
      map_smul,Function.comp_apply] using! hl
  have h₁ := leading_limit hd hy hu hh hx
  have hp := H.expansion (k := 0) hd hy hw (fun _ h => (Nat.not_lt_zero _ h).elim) hh hx
  have h₂ : Tendsto (fun i => stateAt d (pull U g) (τ i) (y+τ i • X i)) l
      (𝓝 (W₀ v d D y (height (d.normal y) x))) := by
    have hh₀ := h₁.sub hp
    rw [funext (hw.1 _ hy),funext (hw.1 _ (H.surface hy)),H.value hd hD hy] at hh₀
    simpa only [difference,pow_zero,div_one,sub_sub_cancel,sub_self,Pi.zero_apply,sub_zero] using hh₀
  have hf := ((h₁.add h₂).mul (H.expansion hd hy hw ih hh hx)).sub hr
  rw [sub_zero,← two_mul] at hf
  exact ⟨ht.mono fun _ hi => hi.1,hf.congr' (ht.mono fun _ hi => hi.2.symm)⟩

end Action

end Corner.OrbitJet
