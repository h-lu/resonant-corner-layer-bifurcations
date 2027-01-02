module
public import Resonant.Fast.Input

@[expose] public noncomputable section
namespace Corner.Fast
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
open Zoom
variable {δ : ℝ}

lemma of_limit {F : ℕ → Controls → ℝ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in atTop, SquareBound (fun r => F i r-a) ε) (H : ℕ → ℝ) :
    Rate H F 0 := by
  refine ⟨1+|a|,by positivity,?_⟩
  filter_upwards [h 1 one_pos] with i hi
  rw [Real.rpow_zero,mul_one]
  refine ((Bound.real.mpr hi).add
    (Bound.const (x := a) (by rw [Real.norm_eq_abs] : ‖a‖ ≤ |a|))).congr ?_
  exact fun _ _ _ _ => Eventually.of_forall fun _ => (sub_add_cancel ..).symm

def product (B : Base N) (U : Family N) (p : Pulses N) (i : ℕ) :=
  restrict B (U (p.H i)) * profile B p i

lemma product_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) {F : Family N}
    (he : ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), SupLE B.d (F h) (C/h))
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), ContinuousOn (F h) B.d.closed) :
    Rate p.H (fun i _ => emb B (product B F p i)) (-1) := by
  obtain ⟨C,hC,he⟩ := he
  obtain ⟨D,hD,hd⟩ := profile_size q hl
  refine Rate.const (show 0 < C*D by positivity) ?_
  filter_upwards [(FiniteMean.center_limit q.built.1).eventually (he.and hg)] with i hi
  have ht := q.built.1.1 i
  refine (emb_mul ..).trans ?_
  rw [Real.rpow_neg_one]
  exact (mul_le_mul (sup (restrict_real (B := B) hi.2) (by positivity) hi.1) (hd i)
    (norm_nonneg _) (by positivity)).trans_eq (by rw [div_eq_mul_inv]; ring)

lemma profile_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) : Rate p.H (fun i _ => emb B (profile B p i)) 0 := by
  obtain ⟨C,hC,h⟩ := profile_size q hl
  exact Rate.const hC (Eventually.of_forall fun i => by simpa using h i)

lemma potential_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) :
    Rate p.H (fun i _ => emb B (product B (Z B.d V) p i)) (-1) :=
  product_rate q hl (Slow.large_scale B.ok q.baseline.ref.2.2.1)
    ((Virial.regular B.ok q.baseline.ref.1).mono fun _ hs _ hx =>
      (hs.space hx).continuousAt.continuousWithinAt)

lemma factor_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hl : Label B.d D) :
    Rate p.H (fun i _ => emb B (product B (Drift.rate B.d V) p i)) (-1) :=
  product_rate q hl (Drift.global B.ok q.baseline.ref.2.2.1)
    ((Virial.regular B.ok q.baseline.ref.1).mono fun _ hs => Drift.rate_cont hs)



structure Captured (B : Base N) (V : Family N) (p : Pulses N) (A₀ : Past N) (i : ℕ)
    (r : Controls) : Prop where
  classical : ClassicalField B.d (p.e i)
  energy : Realizes B (Slow.operate (Slow.frozen B.d p A₀ i r) (p.H i) (p.e i))
    (drive B p i + product B (Z B.d V) p i)
  speed : Drift.factor B p A₀ i r * profile B p i = product B (Drift.rate B.d V) p i

lemma capture (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (hL : 0 < p.L) (hγ : 0 < γ) (ch : Charts B p A₀ Ξ γ T₀ pwr) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      Captured B V p A₀ i (move r u t) := by
  have hh := q.built.1
  filter_upwards [classical q hv hl hu hL hγ,central q,Drift.exact_core q B.ok hl,
    (FiniteMean.center_limit hh).eventually (Virial.regular B.ok q.baseline.ref.1),
    Drift.open_slices ch hh] with i hc hs he hg ht r u hr hu
  filter_upwards [ht _ _ hr hu] with t h
  let w := move r u t
  have hp := (realized hc).1
  have hz : ContinuousOn (Z B.d V (p.H i)) B.d.closed := fun _ hx =>
    (hg.space hx).continuousAt.continuousWithinAt
  refine ⟨hc,?_,?_⟩
  · intro x
    rw [ContinuousMap.add_apply,← (realized hc).2 x,product,ContinuousMap.mul_apply,← hp x,
      ← restrict_real (B := B) hz x]
    change _ + Slow.frozen B.d p A₀ i w x * p.e i x = _
    by_cases hk : (x:E N) ∈ Locality.coreTube B.d D (p.H i)
    · rw [Slow.potential_eq q.past hh,Slow.off_core q.past hh B.ok hl hk,mul_zero,add_zero]
      rfl
    rw [hs x x.2 hk,mul_zero,mul_zero]
    rfl
  have hf : Realizes B (Drift.adjustedRate p B.d A₀ i w) (Drift.factor B p A₀ i w) := h.scaled
  ext x
  rw [product,ContinuousMap.mul_apply,ContinuousMap.mul_apply,← hp x,
    ← restrict_real (B := B) (Drift.rate_cont hg) x,← hf x]
  by_cases hk : (x:E N) ∈ Locality.coreTube B.d D (p.H i)
  · rw [he w x x.2 hk]
  rw [hs x x.2 hk,mul_zero,mul_zero]


end Corner.Fast
