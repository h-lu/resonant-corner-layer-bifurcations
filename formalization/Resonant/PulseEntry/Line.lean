module
public import Resonant.PulseEntry.Make
public import Resonant.Prescription.Means

@[expose] public noncomputable section
namespace Corner.PulseEntry
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}

/-- Bounds along one line. Different lines will be combined only after
their thresholds and constants have been made uniform. -/
def LineField (d : Data N) (K : Set (E N)) (F : ℝ → Field N) (M : Field N → ℝ) (b : ℝ) :=
  Smooth K (F 0) ∧ M (F 0) ≤ b ∧ ∃ v, FieldVariation d K F v ∧ M v ≤ b

def LineValue (f : Line) (b : ℝ) :=
  |f 0| ≤ b ∧ DifferentiableAt ℝ f 0 ∧ |deriv f 0| ≤ b

lemma LineField.mono (hf : LineField d K A₁ M a) (he : a ≤ b) : LineField d K A₁ M b :=
  ⟨hf.1,hf.2.1.trans he,hf.2.2.imp fun _ h => ⟨h.1,h.2.trans he⟩⟩

lemma LineValue.mono (hf : LineValue f₁ a) (he : a ≤ b) : LineValue f₁ b :=
  ⟨hf.1.trans he,hf.2.1,hf.2.2.trans he⟩

lemma LineField.mean (hf : LineField d K A₁ M a) (p : Field N) :
    LineField (d.mean p) K A₁ M a := by
  simpa only [LineField,FieldVariation,Prescription.cov_mean,show (d.mean p).surface =
    d.surface from rfl] using hf

lemma LineValue.const (ha : |a| ≤ b) : LineValue (fun _ => a) b := by
  exact ⟨ha,differentiableAt_const _,by simpa using (abs_nonneg a).trans ha⟩

lemma cov_zero (d : Data N) (k : ℕ) (x : E N) (w : Fin k → E N) : cov d 0 k x w = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp [cov,ih]

lemma variation_const (d : Data N) (hp : Smooth K p) :
    FieldVariation d K (fun _ => p) 0 := by
  refine ⟨fun _ _ => contDiffAt_const,affine_first (by simp),Eventually.of_forall fun _ => hp,
    fun k => affine_first (by simp),fun _ k => affine_first ?_⟩
  simp [cov_zero]

lemma LineField.const (d : Data N) (hp : Smooth K p) (hv : M p ≤ b) (hz : M 0 ≤ b) :
    LineField d K (fun _ => p) M b := ⟨hp,hv,0,variation_const d hp,hz⟩

lemma closed_bound (hd : Geometry d) (hf : Fast d.closed ρ a f) (l : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ d.closed,
      LineField d d.closed (fun t => f e t h) (fun p => ‖iteratedFDeriv ℝ l p x‖) (C*h^a) := by
  obtain ⟨C,hC,hb⟩ := hf.norms l
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hf.ready] with h hb hs e x hx
  exact ⟨fun _ hy => at_x (slice (hs e 0 _ hy)), (hb e x hx).1,
    _,hs.variation hd e,(hb e x hx).2⟩

lemma Piece.residual_bound (b₀ : Piece ν d D L W η K P Q U X) (j l : ℕ) (a : ℝ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ x ∈ d.closed,
      LineField d d.closed (fun t => logged j (PulseIter.error d U P Q X) e t h)
        (fun p => ‖iteratedFDeriv ℝ l p x‖) (C*h^a) :=
  closed_bound b₀.geom ((b₀.residual a).logged j) l

lemma Piece.flat (b₀ : Piece ν d D L W η K P Q U X) (e : ι) :
    ResidualFlat (datum d P Q e 0) (path P Q (trial U X) e 0) := by
  intro i
  have hu := fun a => (b₀.residual a).logged i
  constructor
  · filter_upwards [(hu 0).ready] with h hh _
    exact ⟨fun _ hx => at_x (slice (hh e 0 _ hx)),fun _ _ => contDiffAt_const⟩
  intro j a _
  obtain ⟨C,hC,he⟩ := (hu a j).norm
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with h hh _ x hx
  rw [Pi.zero_apply,sub_zero]
  exact hh e _ hx


end Corner.PulseEntry
