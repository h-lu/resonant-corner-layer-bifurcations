module
public import Resonant.MeanSpec.Aligned

@[expose] public noncomputable section
namespace Corner.MeanSpec
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open Nonlinear Folds Reduce Away Locality MeanZoom
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 440000
variable {N : ℕ} {d : Data N} {B : Base N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Field N)} {U V : Family N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K : ℝ}
  {ι : Type} {R : Regime ι} {α β : ι → ℝ} {Y W F G P Q : ι → Field N}
  {Λ : Refs N} {A : Corner.Jets N} {δ : Line} {I : ι → ℕ}
variable (H : Aligned R v B S D Λ a δ P Q F G L I α β Y W)
include H

def corr (B : Base N) (Y W : ι → Field N) :=
  fun i => pair B (sample B (W i)) (sample B (Y i))

lemma Aligned.overlap_flat (hb : 0 < b) (hb' : b < B.d.r₀) :
    Cost R true (fun i => corr B Y W i - overlap (band B.d D b) (Y i) (W i)) := by
  let T := band B.d D b
  have hl := H.bridge.left.setup.label
  have ho := band_open B.ok hl hb'
  have hs : T ⊆ B.d.Ω := band_domain B.ok hl hb'
  have ht : volume (B.d.Ω \ T) < ⊤ :=
    lt_of_le_of_lt (measure_mono (sdiff_subset.trans subset_closure)) B.ok.compact.measure_lt_top
  have hf₁ := point_cost (B := B) (T := B.d.Ω \ T) (sdiff_subset.trans subset_closure)
    H.left.read H.left.cost
  have hf₂ : FlatOnSet R (fun _ => B.d.Ω \ T) W :=
    fun k => (H.right.off hb k).mono fun _ hi _ hx => hi _ ⟨subset_closure hx.1,hx.2⟩
  have h₃ : FlatOnSet R (fun _ => B.d.Ω \ T) (fun i x => Y i x * W i x) :=
    flat_iff.mpr ((flat_iff.mp hf₂).mul_left hf₁)
  refine (flat_integral ht h₃).congr ?_
  filter_upwards [H.left.reg.cont,H.right.reg.cont] with i hu hw
  have hi : IntegrableOn (fun x => Y i x * W i x) B.d.Ω := Counting.int B.ok (hu.mul hw)
  rw [setIntegral_sdiff ho.measurableSet hi hs,corr,Folds.pair_comm,
    pair_rep (read_sample B hu) (read_sample B hw)]
  rfl

lemma Aligned.orientation (hb : 0 < b) (hb' : b < B.d.r₀) :
    ∀ᶠ i in R.l, let σ := choice (band B.d D b) Y W i
                 0 < σ * overlap (band B.d D b) (Y i) (W i) ∧
                   σ * corr B Y W i = |corr B Y W i| := by
  filter_upwards [H.almost 1,H.overlap_flat hb hb' 1,R.zero.eventually (Iic_mem_nhds
    (by norm_num : (0:ℝ) < 1/4))] with i hi he hp
  rw [Real.rpow_one] at hi he
  exact positive_sign (hi.trans hp) (he.trans hp)


end Corner.MeanSpec
