module
public import Resonant.FiniteMean.Prefix
@[expose] public noncomputable section
namespace Corner.FiniteMean
open Set Filter Topology Metric
open scoped ContDiff Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open RefBuild Physical Annulus
variable {N : ℕ} {d : Data N} {D K O A : Set (E N)} {x y : E N}
  {v : Normal} {p : Pulses N} {U V : Family N} {g f φ ψ : Field N} {χ χ₁ χ₂ : Line}
  {i j n k l J : ℕ} {a b c ρ r s t h C L γ ε P : ℝ}
  {H : ℕ → ℝ} {Y : Set (Field N)} {u w : Controls}
  {F G : Controls → Family N} {R S : Controls → ℝ}

abbrev Request (N : ℕ) :=
  ℕ → (Controls → Field N) → (Controls → Family N) → ℕ → Prop

def Admissible (d : Data N) (P : Controls → Field N) :=
  Bound d.closed 0 (held P) ∧
    ∃ a > 0, ∃ b < d.r₀, OnRing (ann d a b) (held P)

def Feasible (d : Data N) (U : Family N) (J : ℕ) (Q : Request N) :=
  ∀ i P, Bound d.closed 0 (held P) →
    ∀ a > 0, ∀ b < d.r₀, OnRing (ann d a b) (held P) →
    ∀ B : Coefficients d U (ann d a b),
      ∀ᶠ m in atTop, Q i P (B.iter (held P) (3*(J+i))) m

def Radius (d : Data N) (W : Controls → Family N) (i : ℕ) (r : ℝ) :=
  ∀ h ∈ Icc (r/2) (2*r), ∀ k ≤ i, ∀ l ≤ i,
    SquareJet d (fun u x => logD l (fun t => W u t x) h) k (r^2)

lemma radius (hd : Geometry d) (hf : Bound d.closed 3 F) (i : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Radius d F i r := by
  have he (k l : ℕ) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h ∈ Icc (r/2) (2*r),
      SquareJet d (fun u x => logD l (fun t => F u t x) h) k (r^2) := by
    obtain ⟨C,hc,hh⟩ := estimates hd hf k l
    have ht := on_power hc 2
    rw [show ((2:ℕ):ℝ)+1 = 3 by norm_num] at ht
    filter_upwards [on_window hh,ht] with r h₁ h₂ h hw
    exact square_mono (h₁ _ hw) (h₂ _ hw)
  filter_upwards [(eventually_all_finite (finite_Iic i)).mpr (fun k _ =>
    (eventually_all_finite (finite_Iic i)).mpr fun l _ => he k l)] with r hr h ht k hk l hl
  exact hr _ hk _ hl _ ht

variable {P : Controls → Field N} {Q : Request N} {m : ℕ}

structure Realized (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (P : Controls → Field N) (i n : ℕ) (r : ℝ) (F W : Controls → Family N) : Prop where
  ref : Chosen v d D P F
  small : ErrorAt d P F i n r
  size : Radius d W i r
  near : ∀ u h, h ∈ Icc (r/2) (2*r) → F u =ᶠ[𝓝 h] U + (fixed (P u) + W u)
  off : ∃ a > Real.sqrt (2*r), ∃ b < d.r₀, OnRing (ann d a b) W

def Success (v : Normal) (d : Data N) (D : Set (E N)) (U : Family N)
    (H : ℕ → ℝ) (J : ℕ) (Q : Request N) (i : ℕ) (P : Controls → Field N) (m : ℕ) :=
  ∃ F W, Realized v d D U P i (3*(J+i)) (H m) F W ∧ Q i P W m

lemma center_limit (hh : Down H) : Tendsto H atTop (𝓝[>] (0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨hh.2.2,Eventually.of_forall hh.1⟩


end Corner.FiniteMean
