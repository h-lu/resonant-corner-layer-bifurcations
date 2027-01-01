module
public import Resonant.Complement.Error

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

def field (T : Outside.Collar B.d) (Y : Coeff N) (n : ℕ) (p : Pulses N) (i : ℕ) :=
  RefBuild.innerSum T.ρ Y n (p.H i)

def trial (B : Base N) (T : Outside.Collar B.d) (Y : Coeff N) (n : ℕ) (p : Pulses N) (i : ℕ) :=
  restrict B (field (B := B) T Y n p i)

def loss (B : Base N) (T : Outside.Collar B.d) (Y B₀ : Coeff N) (n : ℕ) (p : Pulses N)
    (V : Family N) (W₀ : Past N) :=
  defect B V p W₀ (field (B := B) T Y n p) (field (B := B) T B₀ n p)

lemma realized (s₀ : Slow.Patch B.d D T K) (hy : Slow.SeriesBound T K Y)
    (n : ℕ) (p : Pulses N) (i : ℕ) :
    Realizes B (field (B := B) T Y n p i) (trial B T Y n p i) :=
  restrict_real (Counting.cont (hy.classical s₀ _ _))

lemma loss_rate (q : PulsePrep.Stage v B.d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (s₀ : Slow.Patch B.d D T K)
    (hw : RefBuild.Tube v B.d D T W) (hp : RefBuild.Preliminary B.d T W V₀)
    (hb : Slow.SeriesBound T K B₀) (hy : Slow.Formal T K W B₀ Y) (n : ℕ) :
    Rate p.H (loss B T Y B₀ n p V W₀) (↑(n+1) : ℝ) := by
  have hh := q.built.1
  have hm := Slow.reference hv B.ok s₀.label hw hp
  obtain ⟨C,hC,h₁⟩ := Slow.close q hv B.ok s₀.label hm
  obtain ⟨b,hb',h₂⟩ := hy.approx s₀ hw hp hb hC n
  obtain ⟨c,hc,h₃⟩ := defect_deriv_bound s₀ hy.rapid n
  refine ⟨max b c,lt_max_of_lt_left hb',?_⟩
  have hl := FiniteMean.center_limit hh
  filter_upwards [h₁ n,hl.eventually (h₂.and ((Zoom.smoothN q.baseline.ref.1).and RefBuild.small))]
    with i h₁ hi
  have ht := hh.1 i
  rw [Real.rpow_natCast]
  intro r hr
  constructor
  · have h₄ := (Slow.correction q.past hh B.ok s₀.label hr hr i).1
    have he := defect_rep (B := B) (Ψ := field (B := B) T Y n p)
      (G := field (B := B) T B₀ n p) q.past hh (PulsePrep.cont h₄)
      hi.2.1.1 (hy.rapid.classical s₀ _ _) (Counting.cont (hb.classical s₀ _ _))
    exact (sup he (by positivity) (hi.1 _ (h₁ r hr))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  intro u hu
  obtain ⟨f,hf,hg,he⟩ := (Slow.correction q.past hh B.ok s₀.label hr hu i).2.2
  refine ⟨_,defect_deriv (B := B) (V := V) (Ψ := field (B := B) T Y n p)
    (G := field (B := B) T B₀ n p) hf,?_⟩
  exact (h₃ _ ⟨ht,hi.2.2.2.le⟩ f hf.1 hg he).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))


end Corner.Complement
