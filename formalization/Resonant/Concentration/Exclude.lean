module
public import Resonant.Concentration.Null

@[expose] public noncomputable section
namespace Corner.Concentration
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
variable {n : ℕ} {z u w : E N} {a b M R K L t ε : ℝ} {S : Set (E N)}
    {f g φ : Field N} {U : Family N}
open Physical Counting
variable {c A B : ℝ}
open Outside Virial RefBuild
variable {T : Collar d} {v : Normal} {D : Set (E N)}
open Zoom Flatten
variable {ι : Type} {𝓕 : Ultrafilter ι} {b₀ X : ι → E N}
    {H eig : ι → ℝ} {ψ : ι → Field N} {w₀ : E N}

lemma exclude (hd : Geometry d) (hv : Calibrated v) (hD : Label d D) (hu : Reference v d D U)
    (hh : Tendsto H 𝓕 (𝓝[>] 0)) (he : Tendsto eig 𝓕 (𝓝 0))
    (hm : ∀ᶠ i in 𝓕, Mode d (H i) (U (H i)) (eig i) (ψ i))
    (hz : Tendsto (fun i => noise (side T (H i) (ψ i)) (H i)) 𝓕 (𝓝 0)) : False := by
  obtain ⟨M,hM,R,_,L,_,ht⟩ := pick hd T hu
  let X := fun i => Classical.epsilon (Picked d T M R L (H i) (ψ i))
  have ha : ∀ᶠ i in 𝓕, Picked d T M R L (H i) (ψ i) (X i) := by
    filter_upwards [hh.eventually ht,he.eventually (Iio_mem_nhds zero_lt_one),hm] with i hi ht' hm'
    exact Classical.epsilon_spec (hi _ (le_of_lt ht') _ hm')
  obtain ⟨b,y,r,s,hb,hr,hs⟩ := central_scale hd hh (ha.mono fun _ h => h.mem)
    ⟨R,ha.mono fun _ h => h.gap⟩
  have hx : Tendsto (fun i => offset (H i) (b i) (X i)) 𝓕 (𝓝 (s • d.normal y)) := by
    refine (hr.smul (hb.normal hd)).congr' ?_
    filter_upwards [hs,hb.pos] with i hi hp
    rw [offset,hi,Data.atR,add_sub_cancel_left,mul_smul,inv_smul_smul₀ hp.ne']
  exact (show Blowup 𝓕 d v D U T b X H eig ψ y (s • d.normal y) M R L from
    ⟨hd,hu,hb,he,hm,hM,ha,hx,hz⟩).impossible hv hD

lemma zero_energy (hd : Geometry d) (T : Collar d) (hu : Reference v d D U)
    (hh : Tendsto H 𝓕 (𝓝[>] 0)) (he : Tendsto eig 𝓕 (𝓝 0))
    (hm : ∀ᶠ i in 𝓕, Mode d (H i) (U (H i)) (eig i) (ψ i))
    {δ : ι → ℝ} (hδ : Tendsto δ 𝓕 (𝓝 0))
    (hs : ∀ᶠ i in 𝓕, speedForm d U (H i) (ψ i) ≤ δ i) :
    Tendsto (fun i => noise (side T (H i) (ψ i)) (H i)) 𝓕 (𝓝 0) := by
  obtain ⟨B,_,ht⟩ := estimate hd T hu
  have h0 := hh.mono_right nhdsWithin_le_nhds
  have hb := (hδ.add (h0.sqrt.const_mul B)).div_const 2
  simp only [Real.sqrt_zero,mul_zero,add_zero,zero_div] at hb
  have hv : Tendsto (fun i => ∫ x, side T (H i) (ψ i) x) 𝓕 (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => integral_nonneg (side_nonneg T (H i) (ψ i))) ?_ hb
    filter_upwards [hh.eventually ht,he.abs.eventually (Iio_mem_nhds
      (show |(0:ℝ)| < 1 by simp)),hm,hs] with i ht' ha hm' hs'
    linarith only [ht' _ (le_of_lt ha) _ hm',hs']
  simpa only [noise,mul_zero,add_zero] using!
    (hv.const_mul (2 * ∫ z : E N, kernel z)).add h0

end Corner.Concentration
