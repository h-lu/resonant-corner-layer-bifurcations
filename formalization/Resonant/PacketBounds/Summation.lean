module
public import Resonant.PacketBounds.Degrees

@[expose] public noncomputable section
namespace Corner.PacketBounds
open Set Filter Topology MeasureTheory Meridian Away ModelTail
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {r k n N : ℕ} {v : Normal} {M : Fin r → Cylinder} {h a b t l s c C : ℝ}
  {A : Set ℝ} {e : Fin k → Packet r} {u w y z : Packet r} {x : Corner.E k}
  {S : Scale} {P : Packets.System v M h} {j : Fin r} {m : ℤ}
  {f g : Wave} {ι κ : Type} {R : Regime ι} {T : Regime κ} {σ : κ → ι}
  {U W Y : ι → Packet r} {B K : ι → ℝ} {F G : ι → Wave}
open Packets
open RankOne
open GraphBounds


lemma uniform_growth {V : ι × ℤ → ℝ} (hv : Growth (degrees R) V) :
    ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ m, V (i,m) ≤ K i := by
  obtain ⟨C,hC,k,hk⟩ := hv
  exact ⟨_,Variation.Growth.power R.scale hC k,(degrees_iff.mp hk).mono fun i hi m => (hi m).2⟩

lemma uniform_local {V : ι × ℤ → Wave} (hv : Local (degrees R) V) :
    ∃ C > 0, ∃ K, Growth R K ∧ ∀ᶠ i in R.l, ∀ m, Moments C (K i) (V (i,m)) := by
  obtain ⟨C,hC,H,hh,hd⟩ := hv.decay
  obtain ⟨K,hk,he⟩ := uniform_growth hh
  refine ⟨C,hC,K,hk,?_⟩
  filter_upwards [degrees_iff.mp hd,he] with i hi hj m
  exact (hi m).mono hC.le le_rfl (hj m)

lemma word_sum (d : List Words.Letter) (J : Finset ℤ) {V : ℤ → Wave}
    (hv : ∀ m, rapidWave (V m)) (he : ∀ m, waveNorm (Words.run d (V m)) ≤ C) :
    waveNorm (Words.run d (∑ m ∈ J, V m)) ≤ J.card * C := by
  induction J using Finset.induction_on with
  | empty =>
    have hz : Words.run d 0 = 0 := by simpa using Words.run_mul d zero_rapid (0:ℂ)
    simp [hz]
  | @insert j J hj ih =>
    have hs := sum_rapid J (fun m _ => hv m)
    rw [Finset.sum_insert hj,Words.run_add d (hv j) hs,Finset.card_insert_of_notMem hj]
    refine (Trial.wave_add (Words.rapid d (hv j)) (Words.rapid d hs)).trans
      ((add_le_add (he j) ih).trans_eq ?_)
    push_cast
    ring

lemma moment_sum (J : Finset ℤ) {V : ℤ → Wave}
    (hv : ∀ m, rapidWave (V m)) (he : ∀ m, Moments C t (V m)) :
    Moments C (J.card * t) (∑ m ∈ J, V m) := by
  intro n
  have hh : up n (∑ m ∈ J, V m) = ∑ m ∈ J, up n (V m) := by
    funext z x
    simp only [ModelTail.up,Finset.sum_apply,Finset.mul_sum]
  rw [hh,mul_left_comm]
  exact word_sum [] J (V := fun m => up n (V m)) (fun m => up_rapid n (hv m))
    (fun m => he m n)

theorem local_sum {V : ι × ℤ → Wave} (hv : Local (degrees R) V) {J : ι → Finset ℤ}
    (hc : Growth R (fun i => ((J i).card:ℝ))) :
    Local R (fun i => ∑ m ∈ J i, V (i,m)) := by
  have hr := degrees_iff.mp hv.rapid
  refine ⟨⟨hr.mono (fun i hi => sum_rapid _ (fun m _ => hi m)),fun d => ?_⟩,?_⟩
  · obtain ⟨B,hb,he⟩ := uniform_growth (hv.growth d)
    apply grow_le (hc.mul hb R.scale) (Eventually.of_forall fun _ => Quartic.wave_nonneg _)
    filter_upwards [he,hr] with i hi hj
    exact word_sum d (J i) hj hi
  obtain ⟨C,hC,K,hk,he⟩ := uniform_local hv
  refine ⟨C,hC,_,hc.mul hk R.scale,?_⟩
  filter_upwards [he,hr] with i hi hj
  exact moment_sum (J i) hj hi

end Corner.PacketBounds
