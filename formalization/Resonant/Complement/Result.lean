module
public import Resonant.Complement.Compare

@[expose] public noncomputable section
namespace Corner.Complement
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

def slowSource (p : Pulses N) (i : ℕ) := p.H i ^ 2 • Lap (p.f i)

def response (B : Base N) (p : Pulses N) (A₀ : Past N)
    (Ξ : ℕ → Controls → ScalarChart N) (i : ℕ) (r : Controls) :=
  weighted B (vectorAt B Ξ i r) (solution B p A₀ Ξ (slowSource p) i r)

lemma weighted_limit (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (s₀ : Slow.Patch B.d D T K) (hne : D.Nonempty) (hw : RefBuild.Tube v B.d D T W)
    (hp : RefBuild.Preliminary B.d T W V₀) (hb : Slow.SeriesBound T K B₀)
    (hy : Slow.Formal T K W B₀ Y)
    (he : ∀ y ∈ D, Y 0 y = NormalODE.push (Zoom.root B.d y) w)
    (hm : PulsePrep.Mean v w J₂)
    (hs : ∀ n, field (B := B) T B₀ (n+2) p = slowSource p) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound (fun r => response B p A₀ Ξ i r - J₂) ε := by
  have hh := q.built.1
  obtain ⟨a,ha⟩ := ch.vector hh
  obtain ⟨c,hc⟩ := difference q hv hu hL hγ hf ch s₀ hw hp hb hy
  obtain ⟨n,hn⟩ := exists_nat_gt (-(a+a+c))
  have h := (ha.mul ha hh).bilin (hc (n+2)) hh (pair B)
  rw [hs n] at h
  have ht := h.small hh (by push_cast; linarith) (half_pos hε)
  filter_upwards [ht,trial_mean q hv hu hL hγ hf ch s₀ hne hy.rapid he hm (n+2) (half_pos hε)]
    with i hi hj
  have hb := (Bound.real.mpr hj).sub hi
  rw [add_halves] at hb
  refine Bound.real.mp (hb.congr ?_)
  intro r u _ _
  refine Eventually.of_forall fun t => ?_
  simp only [response,weighted,map_sub]
  ring

theorem slow_inverse (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hl : Label B.d D) (hne : D.Nonempty)
    (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound (fun r => response B p A₀ Ξ i r - J₂) ε := by
  obtain ⟨T,W,V₀,hw,hp⟩ := RefBuild.preliminary_exists B.ok hv hl
  obtain ⟨M,_,hM⟩ := q.trials
  obtain ⟨hc,hs,_⟩ := q.tests.1 p.χ₂ (by simp)
  obtain ⟨w,hf',he⟩ := q.tests.2.2.2.2.2
  obtain ⟨s₀,hb,hg,Y,hy,h₁⟩ := Slow.formal_drive B.ok hv hl hw M hc hs hf'
  have hm : PulsePrep.Mean v w J₂ := by
    refine ⟨hf'.1.continuous,?_⟩
    rw [he]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm ..)
  refine weighted_limit q hv hu hL hγ hf ch s₀ hne hw hp hb hy h₁ hm ?_ hε
  intro n
  funext i
  rw [field,slowSource,hM]
  exact hg _ (q.built.1.1 i) n


end Corner.Complement
