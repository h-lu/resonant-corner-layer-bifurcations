module
public import Resonant.RingGap.Select

@[expose] public noncomputable section
namespace Corner.RingGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Locality
variable {ι : Type} {R : Regime ι} {i j k n : ℕ}
  {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V F G : Family N}
  {φ ψ f g : Field N} {z w q u : X B} {v : Normal}
  {a b c r t s h κ γ L K ε η : ℝ} {x y : E N}
  {I : ι → ℕ} {α β : ι → ℝ} {Φ Ψ : ι → Field N} {Y W : ι → Family N}
  {H ν : ℕ → ℝ} {J : ℕ → ℕ} {Ψ₀ : ℕ → Field N}
variable {Y₀ : ℕ → Field N} {ξ : ι → X B} {ρ : ι → ℕ} {hh : Down H}

/-- A possible velocity of the correction at a center. -/
def Test (B : Base N) (D : Set (E N)) (h : ℝ) (w : X B) :=
  ‖w‖ ≤ h^2 ∧ ∀ x : B.d.closed, x.val ∈ coreTube B.d D h → w x = 0

def response (B : Base N) (h : ℝ) (w z : X B) :=
  (2/h) * pair B z (w*z)

lemma test (R : Regime ι) (hV : Reference v B.d D V) (hv : Calibrated v)
    (hl : Label B.d D) (hL : 0 < L) (K : ℝ) :
    ∀ᶠ i in R.l, ∀ g, Remote B.d D (R.h i) (V (R.h i)) g →
      ∀ b, |b| ≤ 5/4 * R.h i^L → ∀ ψ, Mode B.d (R.h i) g b ψ →
      ∀ w, Test B D (R.h i) w → |response B (R.h i) w (sample B ψ)| ≤ R.h i^K := by
  let T := fun i => {z : Field N × ℝ × Field N × X B |
    (Remote B.d D (R.h i) (V (R.h i)) z.1 ∧ |z.2.1| ≤ 5/4 * R.h i^L ∧
      Mode B.d (R.h i) z.1 z.2.1 z.2.2.1) ∧ Test B D (R.h i) z.2.2.2}
  let S := across R T
  let Z := fun z : ι × Field N × ℝ × Field N × X B => z.2.2.2.2
  have M : Packet B S D V L (fun z => z.2.1) (fun z => z.2.2.1)
      (fun z => z.2.2.2.1) := ⟨hL,over_iff.mpr (Eventually.of_forall fun _ _ hz => hz.1)⟩
  have hw : ∀ᶠ i in S.l, Test B D (S.h i) (Z i) :=
    over_iff.mpr (Eventually.of_forall fun _ _ hz => hz.2)
  have hz : Cost S false Z :=
    Cost.of_le (show Rate S false (fun i => S.h i ^ 2) from by simpa using Rate.power S (2:ℝ))
      (hw.mono fun _ hi => hi.1)
  have hp := M.times hV hv hl hz (hw.mono fun _ hi => hi.2)
  have hr := (pair_right (M.modes hV) hp).mul_left ((Cost.const S (2:ℝ)).mul (Isolate.inv S))
  filter_upwards [over_iff.mp (hr K)] with i hi g hg b hb ψ hm w hw
  rw [response,div_eq_mul_inv]
  exact hi (g,b,ψ,w) ⟨⟨hg,hb,hm⟩,hw⟩

def Threshold (B : Base N) (D : Set (E N)) (U V : Family N) (h L γ : ℝ) (i : ℕ)
    (ψ : Field N) (ε : ℝ) :=
  Count B.d h (U h) (Iio (-(h^L))) i ∧ Stable B D V h L i ∧
  ∀ F, At B F h → Remote B.d D h (V h) (F h) →
    (∃ φ, Located B D V F h L γ i ψ φ ε) ∧
    ∀ φ, Mode B.d h (F h) (level B F i h) φ →
      ∀ w, Test B D h w → |response B h w (sample B φ)| ≤ ε

lemma threshold (hV : Reference v B.d D V) (hv : Calibrated v) (hl : Label B.d D)
    (hg : Background B U V D H L γ Ψ₀ J Y₀) (K : ℝ) :
    ∀ᶠ i in atTop, Threshold B D U V (H i) L γ (J i) (Ψ₀ i) (H i^K) := by
  let R := centers hg.down
  let T := fun i => {F : Family N | At B F (H i) ∧ Remote B.d D (H i) (V (H i)) (F (H i))}
  have he := selection (R := across R T) (Y := Prod.snd) hV hv hl hg (range_fst R T)
    (fun _ => rfl) (over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)) K
  filter_upwards [hg.event,over_iff.mp he,test R hV hv hl hg.pos K] with i hi hj ht
  have hs := hi.2.2.1
  exact ⟨hi.1,hs,fun F hf hr => ⟨hj F ⟨hf,hr⟩,
    ht _ hr _ (hs.keep hf hr).le⟩⟩


end Corner.RingGap
