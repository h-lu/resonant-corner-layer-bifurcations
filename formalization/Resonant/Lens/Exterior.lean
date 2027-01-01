module
public import Resonant.Lens.Dense

@[expose] public noncomputable section
namespace Corner.Lens
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {N : ℕ} {d e : Data N} {x y : E N} {s t r : ℝ} {i j k m : ℕ}
    {p q g : Field N} {ι κ X Y Z : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Gauge OuterPath
variable {M : Setup N} {L L' A B : ℝ} {v : Normal} {R : Whorl.Branches M.P v}
variable {b : ι → Probe M} {p₀ : Probe M} {f g u w : Piece N}
variable {V : OuterPath.Sequence N} {W : Profile N}


def exterior (b : ι → Probe M) := ∀ i, OuterPath.Far M (b i).spot

structure Range (b : ι → Probe M) (L : ℝ) : Prop where
  far : exterior b
  nonneg : 0 ≤ L
  upper : L ≤ expo
  step : Resolves b L expo (distance M)

lemma Range.direct (h : exterior b) : Range b expo :=
  ⟨h,expo_pos.le,le_rfl,Resolves.direct _ _ le_rfl⟩

lemma Range.away (h : exterior b) (hx : ∀ i, M.r ≤ bdryDist (b i).d (b i).x) :
    Range b 0 := by
  refine ⟨h,le_rfl,expo_pos.le,Resolves.away le_rfl ?_⟩
  obtain ⟨c,hc,he⟩ := phase_lower M
  exact ⟨c,hc,fun i => (he _ (b i).spot.member _ (h i) (hx i)).trans (le_abs_self _)⟩

def bulkPart (M : Setup N) (V : OuterPath.Sequence N) (k : ℕ) : Piece N :=
  fun a _ => bulk a.d (distance M a) (OuterPath.fiber V a) k
def adjust (M : Setup N) (V : OuterPath.Sequence N) (k : ℕ) : Piece N :=
  fun a _ => correction (mass a) (distance M a) (OuterPath.fiber V a) k
def outerPart (M : Setup N) (V : OuterPath.Sequence N) (k : ℕ) : Piece N :=
  fun a _ => approx M V k a
def outerRest (M : Setup N) (V : OuterPath.Sequence N) (k : ℕ) : Piece N :=
  fun a _ h => outerLeft (distance M a) (err M a) (base a) (OuterPath.fiber V a) k (eps h)

lemma outer_add (M : Setup N) (V : OuterPath.Sequence N) (k : ℕ) :
    outerPart M V k = bulkPart M V k + adjust M V k := rfl

lemma eps_power (b : ι → Probe M) (L : ℝ) (k : ℕ) :
    Cost b L (k+3) (fun _ _ h _ => eps h ^ (k+2)) :=
  ((Cost.power b L expo).pow (k+2)).lower (by
    unfold expo; push_cast; linarith [(show (0:ℝ) ≤ k by positivity)])

namespace Range
variable (H : Range b L)
include H
lemma member (i : ι) : (b i).x ∈ off (b i).d := M.off _ (H.far i)

lemma waves (h : Waves M W) : Cost b L 0 (pickup W (distance M) expo) :=
  waves_cost h H.far H.step H.nonneg
    ((phase_stable M).bound H.far) (fun _ _ => rfl)
    (fun i => (M.phase (b i).spot.member).nonneg _ (H.member i))

lemma main : Cost b L 0 (fixedField base) :=
  Cost.slow ((base_stable M).bound H.far) H.nonneg

variable (hv : OuterPath.Built M V)
include hv

lemma basic (k : ℕ) : Cost b L 0 (bulkPart M V k) :=
  H.main.add ((Cost.power b L expo).times
    ((Cost.power b L expo).truncation expo_pos.le
      (W := fun j => pickup (V j) (distance M) expo) (fun j => H.waves (hv.waves j)) k)
        (by simpa using expo_pos.le))

lemma increment (k : ℕ) : Cost b L (k+3) (bulkPart M V (k+1) - bulkPart M V k) := by
  have hh := (eps_power b L k).times (H.waves (hv.waves (k+1))) (C := k+3) (by simp)
  refine hh.congr fun _ => .of_forall fun _ => ?_
  simp [Probe.read,bulkPart,bulk,partial_next,pickup,OuterPath.fiber,sample,eps]

lemma correction_cost (k : ℕ) : Cost b L (k+3) (adjust M V k) :=
  (eps_power b L k).times (H.waves (Waves.wave (hv.waves k).flux (Modes.wave _ le_rfl 1)))
    (by simp)

lemma leftover (k : ℕ) : Cost b L 0 (outerRest M V k) := by
  have ht := (Cost.power b L expo).higher expo_pos.le
    (W := fun j => pickup (V j) (distance M) expo) (fun j => H.waves (hv.waves j)) k
  have hs := H.waves (OuterPath.source (L := V) (j := k) fun i _ => hv.waves i)
  have hh := H.waves (hv.waves k).slow
  exact (((Cost.power b L expo).times ht (C := 0) (by simpa using expo_pos.le)).sub hs).sub
    ((Cost.power b L expo).times hh (by simpa using expo_pos.le))

end Range

end Corner.Lens
