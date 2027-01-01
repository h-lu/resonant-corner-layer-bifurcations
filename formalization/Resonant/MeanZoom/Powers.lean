module
public import Resonant.MeanZoom.BootError

@[expose] public noncomputable section
namespace Corner.MeanZoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped ContDiff RealInnerProductSpace NNReal Classical
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Outside Zoom
variable {N n j k : ℕ} {d : Data N} {S : Set (Field N)} {D : Set (E N)}
  {x y e : E N} {f g u p : Field N} {s r₀ ε : ℝ}
  {ι : Type} {l : Filter ι} {U : Ultrafilter ι} {A P Q : ι → Field N}
  {b a : ι → E N} {r h c t : ι → ℝ} {B θ κ C ρ : ℝ} {M : ℕ} {v : Normal}
  {R : Refs N} {W : Jets N} {Y : Directions N}


lemma Sheet.force (J : Sheet v d S D R) (hc : Moderate l h c) (hh : Tendsto h l (𝓝[>] 0))
    (hp : ∀ᶠ i in l, P i ∈ S) (ht : ∀ᶠ i in l, t i ∈ Ioc 0 1) :
    SmallJets l d (fun i => c i*h i*t i^2) (resR d D R P h) := by
  obtain ⟨K,hK⟩ := hc
  refine J.res_small hp hh (-K) ?_
  filter_upwards [hK,ht,hh.eventually (Ioo_mem_nhdsGT one_pos)] with i hi ht hh
  rw [Real.rpow_neg hh.1.le,inv_inv,abs_mul,abs_mul,abs_of_pos hh.1,abs_of_pos (pow_pos ht.1 _)]
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh.1.le)
    (pow_le_one₀ ht.1.le ht.2)).trans ((mul_le_of_le_one_right (abs_nonneg _) hh.2.le).trans hi)

structure Tight (l : Filter ι) (d : Data N) (S : Set (Field N)) (D : Set (E N)) (R : Refs N) (s : ℝ)
    (h : ι → ℝ) (P A : ι → Field N) : Prop where
  small : Tendsto h l (𝓝[>] 0)
  pos : 0 < s
  picks : ∀ᶠ i in l, P i ∈ S
  solves : ∀ᶠ i in l, Solves (d.mean (P i)) (h i) (A i)
  close : ∀ᶠ i in l, SupLE d (diffR d D R P A h i) (h i^(1+s))

lemma Tight.coarse (H : Tight l d S D R s h P A) :
    ∀ᶠ i in l, SupLE d (diffR d D R P A h i) (h i) := by
  filter_upwards [H.small.eventually (Ioo_mem_nhdsGT one_pos),H.close] with i hi he x hx
  apply (he x hx).trans
  simpa using Real.rpow_le_rpow_of_exponent_ge hi.1 hi.2.le
    (show (1:ℝ) ≤ 1+s from le_add_of_nonneg_right H.pos.le)




end Corner.MeanZoom
