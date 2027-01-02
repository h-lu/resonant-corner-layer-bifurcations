module
public import Resonant.Locality.Speed

@[expose] public noncomputable section
namespace Corner.Locality
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open MeasureTheory TopologicalSpace Physical Outside Nonlinear Folds Reduce Away
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B B' : Base N} {x y z : E N} {D Ω T : Set (E N)} {U V F G : Family N}
  {v : Normal} {u w f g φ ψ : Field N} {i j k n : ℕ} {a b c h r s t : ℝ}
  {ι : Type} {R : Regime ι} {S : Set ℝ} {α β : ι → ℝ} {Y W : ι → Field N} {p q : ι → X B}


lemma Wave.density_integrable (M : Wave R v B D U F S a α Y) :
    ∀ᶠ i in R.l, IntegrableOn (density B.d U (R.h i) (Y i)) B.d.Ω := by
  filter_upwards [R.down.eventually (Virial.regular B.ok M.site.ref.1),M.event] with i hi he
  exact density_int B.ok hi he.2.1

variable {L : ℝ} {I : ι → ℕ}
namespace Aligned
variable (H : Aligned R v B B' D U V F G S a L I α β Y W)
include H

lemma rate_close (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) :
    Cost R true (fun i => rate B.d U (R.h i) (α i) (Y i) - rate B'.d V (R.h i) (β i) (W i)) := by
  let T := band B.d D b
  have hm : MeasurableSet T := (band_open B.ok H.bridge.left.label (hf.lt.trans hf.stop)).measurableSet
  have hs : T ⊆ B.d.Ω := band_domain B.ok H.bridge.left.label (hf.lt.trans hf.stop)
  have hs' : T ⊆ B'.d.Ω := (show T = band B'.d D b from H.bridge.same_band b).symm ▸
    band_domain B'.ok H.bridge.right.label (hf'.lt.trans hf'.stop)
  have h₁ := flat_integral (finite_vol B.ok hs) (H.density_match hf hf')
  have h₂ := (H.left.far_density hf.start).sub (H.right.far_density hf'.start)
  have h₃ := H.close.mul_left (Cost.const _ (2:ℝ))
  refine ((h₃.add h₁).add h₂).congr ?_
  filter_upwards [H.left.density_integrable,H.right.density_integrable] with i hi hj
  simp only [Pi.sub_apply,rate,← H.bridge.same_band b,← show T = band B.d D b from rfl]
  rw [integral_sub (hi.mono_set hs) (hj.mono_set hs'),
    setIntegral_sdiff hm hi hs,setIntegral_sdiff hm hj hs']
  ring

lemma speeds (hf : SliceCut B.d D b c f) (hf' : SliceCut B'.d D b c f) (K : ℝ) :
    ∀ᶠ i in R.l, Same B.d (F (R.h i)) (U (R.h i)) → Same B'.d (G (R.h i)) (V (R.h i)) →
      |speedForm B.d U (R.h i) (Y i) - speedForm B'.d V (R.h i) (W i)| ≤ R.h i^K ∧
      ∃ l m, l (R.h i) = α i ∧ m (R.h i) = β i ∧
        SimpleSpeed B.d U (R.h i) (I i) (Y i) l ∧ SimpleSpeed B'.d V (R.h i) (I i) (W i) m ∧
        |logD 1 l (R.h i) - logD 1 m (R.h i)| ≤ R.h i^K := by
  filter_upwards [H.event,H.rate_close hf hf' K,H.bridge.left.speed R,H.bridge.right.speed R]
    with i hi he h₁ h₂ hs ht
  obtain ⟨hl,l,h₀,hp⟩ := h₁ hs _ _ _ hi.1.left.ord hi.1.left.simple hi.2.1
  obtain ⟨hm,m,hm',hq⟩ := h₂ ht _ _ _ hi.1.right.ord hi.1.right.simple hi.2.2
  rw [hl,hm]
  exact ⟨he,l,m,h₀,hm',hp,hq,by rw [hp.2.2.2,hq.2.2.2,hl,hm]; exact he⟩

end Aligned

end Corner.Locality
