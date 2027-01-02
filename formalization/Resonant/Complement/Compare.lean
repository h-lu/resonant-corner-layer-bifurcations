module
public import Resonant.Complement.Projection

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

def solution (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (Ψ : ℕ → Field N) (i : ℕ) (r : Controls) :=
  reducedAt B p A₀ Ξ i r (restrict B (Ψ i))

lemma compare (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (ch : Charts B p A₀ Ξ γ T₀ pwr) (s₀ : Slow.Patch B.d D T K)
    (hy : Slow.SeriesBound T K Y) (hb : Slow.SeriesBound T K B₀) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ t in 𝓝 (0:ℝ),
      let w := move r u t
      trial B T Y n p i - solution B p A₀ Ξ (field (B := B) T B₀ n p) i w =
      overlap B T Y n p Ξ i w • vectorAt B Ξ i w +
        reducedAt B p A₀ Ξ i w (loss B T Y B₀ n p V W₀ i w) := by
  have hh := q.built.1
  filter_upwards [ch.slices hh,(FiniteMean.center_limit hh).eventually
    (Zoom.smoothN q.baseline.ref.1)] with i hs he r u hr hu
  obtain ⟨_,hw,_⟩ := (Slow.correction q.past hh B.ok s₀.label hr hu i).2.2
  filter_upwards [hs r u hr hu,hw.2.2.1] with t ht hw
  let w := move r u t
  have he' := defect_rep (B := B) (Ψ := field (B := B) T Y n p) (G := field (B := B) T B₀ n p)
    q.past hh (PulsePrep.cont hw) he.1 (hy.classical s₀ _ _) (Counting.cont (hb.classical s₀ _ _))
  have hi : solution B p A₀ Ξ (field (B := B) T B₀ n p) i w =
      remove (vectorAt B Ξ i w) (trial B T Y n p i) -
      reducedAt B p A₀ Ξ i w (loss B T Y B₀ n p V W₀ i w) :=
    inverse_error ht (hy.classical s₀ n _) (realized s₀ hy n p i) he' (realized s₀ hb n p i)
  dsimp only
  rw [hi,remove_apply,overlap]
  unfold w
  abel

lemma difference (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hu : Reference v B.d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p B.d D U A₀ γ p₀ Ξ) (ch : Charts B p A₀ Ξ γ T₀ pwr)
    (s₀ : Slow.Patch B.d D T K) (hw : RefBuild.Tube v B.d D T W)
    (hp : RefBuild.Preliminary B.d T W V₀) (hb : Slow.SeriesBound T K B₀)
    (hy : Slow.Formal T K W B₀ Y) :
    ∃ c, ∀ n : ℕ, Rate p.H
      (fun i r => trial B T Y n p i - solution B p A₀ Ξ (field (B := B) T B₀ n p) i r)
      ((↑(n+1) : ℝ) + c) := by
  have hh := q.built.1
  obtain ⟨a,ha⟩ := ch.vector hh
  obtain ⟨b,hb'⟩ := ch.inverse hh
  refine ⟨min a b,fun n => ?_⟩
  have ht := overlap_rate q hv hu hL hγ hf ch s₀ hw hp hy.rapid n
  have h₁ := ha.smul ht hh
  have h₂ := hb'.app (loss_rate q hv s₀ hw hp hb hy n) hh
  rw [add_comm b] at h₂
  exact ((h₁.lower hh (add_le_add le_rfl (min_le_left ..))).add
    (h₂.lower hh (add_le_add le_rfl (min_le_right ..)))).congr (compare q ch s₀ hy.rapid hb n)


end Corner.Complement
