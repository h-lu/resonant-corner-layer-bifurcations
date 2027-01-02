module
public import Resonant.Drift.Velocity

@[expose] public noncomputable section
namespace Corner.Drift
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
variable (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
  (hv : Calibrated v) (hu : Reference v B.d D U) (hL : 0 < p.L)
  (hγ : 0 < γ) (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
include q hv hu hL hγ hf ch

lemma rapid_source (s₀ : Slow.Patch B.d D T K) (hw : RefBuild.Tube v B.d D T W)
    (hp : RefBuild.Preliminary B.d T W V₀) (hb : Slow.SeriesBound T K B₀)
    (hy : Slow.Formal T K W B₀ Y)
    (hs : ∀ n, field (B := B) T B₀ (n+2) p = Ψ) (b : ℝ) :
    Rate p.H (fun i r => pair B (velocity B Ξ i r) (restrict B (Ψ i))) b := by
  have hh := q.built.1
  obtain ⟨x,hx⟩ := ch.vector hh
  obtain ⟨y,hy'⟩ := velocity_poly ch hh
  obtain ⟨z,hz⟩ := slope_poly ch hh
  obtain ⟨k,hk⟩ := exists_nat_gt (|b|+|x|+|y|+|z|)
  let n := k+2
  let m := ((n+1:ℕ):ℝ)
  have he : b ≤ m ∧ b ≤ x+m ∧ b ≤ y+m ∧ b ≤ z+m := by
    dsimp only [m,n]
    push_cast
    constructor
    · linarith [le_abs_self b,abs_nonneg x,abs_nonneg y,abs_nonneg z]
    refine ⟨?_,?_,?_⟩ <;> linarith [le_abs_self b,neg_le_abs x,neg_le_abs y,neg_le_abs z,
      abs_nonneg x,abs_nonneg y,abs_nonneg z]
  have h₁ := overlap_rate q hv hu hL hγ hf ch s₀ hw hp hy.rapid n
  have h₂ := overlap_rate q hv hu hL hγ hf ch s₀ hw hp hb n
  have h₃ := overlap_rate q hv hu hL hγ hf ch s₀ hw hp (combined_rapid hw hy.rapid) n
  have h₄ := loss_rate q hv s₀ hw hp hb hy n
  have h₅ := remainder_rate q hv ch s₀ hw hp hy.rapid n
  have h₆ := (hz.mul h₁ hh).lower hh he.2.2.2
  have h₇ := ((eigen_rate hh hf m).mul
    (hy'.bilin (trial_rate s₀ hy.rapid hh n) hh (pair B)) hh).lower hh
      (show b ≤ m+(y+0) by linarith [he.2.2.1])
  have h₈ := (hy'.bilin h₄ hh (pair B)).lower hh he.2.2.1
  have h₉ := (h₂.lower hh he.1).add ((hx.bilin h₄ hh (pair B)).lower hh he.2.1)
  have h₁₀ := ((Rate.fixed p.H (2:ℝ)).mul h₉ hh).lower hh (le_of_eq (zero_add _).symm)
  have h₁₁ := (h₃.lower hh he.1).add ((hx.bilin h₅ hh (pair B)).lower hh he.2.1)
  refine ((((h₆.add h₇).sub h₈).sub h₁₀).sub h₁₁).congr ?_
  rw [← hs k]
  exact transfer q ch s₀ hy.rapid hb W n

theorem slow_derivative (hl : Label B.d D) (b : ℝ) :
    Rate p.H (fun i r => pair B (velocity B Ξ i r) (restrict B (slowSource p i))) b := by
  obtain ⟨T,W,V₀,hw,hp⟩ := RefBuild.preliminary_exists B.ok hv hl
  obtain ⟨M,_,hM⟩ := q.trials
  obtain ⟨hc,hs,_⟩ := q.tests.1 p.χ₂ (by simp)
  obtain ⟨w,hf',_⟩ := q.tests.2.2.2.2.2
  obtain ⟨s₀,hb,hg,Y,hy,_⟩ := Slow.formal_drive B.ok hv hl hw M hc hs hf'
  refine rapid_source q hv hu hL hγ hf ch s₀ hw hp hb hy ?_ b
  intro n
  funext i
  rw [Corner.Complement.field,slowSource,hM]
  exact hg _ (q.built.1.1 i) n



theorem slow_value (hl : Label B.d D) (b : ℝ) :
    Rate p.H (fun i r => pair B (vectorAt B Ξ i r) (restrict B (slowSource p i))) b := by
  obtain ⟨T,W,V₀,hw,hp⟩ := RefBuild.preliminary_exists B.ok hv hl
  obtain ⟨M,_,hM⟩ := q.trials
  obtain ⟨hc,hs,_⟩ := q.tests.1 p.χ₂ (by simp)
  obtain ⟨w,hf',_⟩ := q.tests.2.2.2.2.2
  obtain ⟨s₀,hb,hg,Y,hy,_⟩ := Slow.formal_drive B.ok hv hl hw M hc hs hf'
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have he := overlap_rate q hv hu hL hγ hf ch s₀ hw hp hb (n+2)
  refine (he.lower q.built.1 (show b ≤ (↑(n+2+1) : ℝ) by push_cast; linarith)).congr ?_
  refine Eventually.of_forall fun i _ _ _ _ => Eventually.of_forall fun _ => ?_
  rw [overlap,trial,Corner.Complement.field,slowSource,hM,hg _ (q.built.1.1 i)]


end Corner.Drift
