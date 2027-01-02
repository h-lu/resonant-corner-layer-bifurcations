module
public import Resonant.ShapeTail.Wide

@[expose] public noncomputable section
namespace Corner.ShapeTail
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {v : Normal} {M : Cylinder} {P : Revolution} {Y : ℝ → Cylinder}
  {F G U : (ℝ × ℝ) → Line} {f g : Line} {a b x h c r s u t C B ε δ ρ η : ℝ}
  {n m j i : ℕ} {K : Set ℝ} {W : ShapeJets} {p : ℝ × ℝ}
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open NormalODE ShapeAngle
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {O : Set X} {H J : X → Line} {b₀ b₁ : X → ℝ} {m₀ m₁ : ℤ}
  {V : Line}
open ShapeODE ShapeDefect Sample Gauge
variable {S : ℕ → Profile} {θ : Line} {α : ℕ → ℝ} {z : ℝ}
  {ι : Type} {I : Set ℝ}
open ShapeCut ShapeSum
variable {k J : ℕ} {q : ShapeCut.Box}

def logBox (ρ h : ℝ) (q : ShapeCut.Box) : ShapeCut.Box :=
  (ρ * Real.exp q.1,h * Real.exp q.2.1,q.2.2)

def term (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ)
    (ρ h : ℝ) (j : ℕ) (q : ShapeCut.Box) :=
  sumTerm P S θ α j (ρ * Real.exp q.1) (h * Real.exp q.2.1) q.2.2.1 q.2.2.2

def finite (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ)
    (ρ h : ℝ) (n : ℕ) (q : ShapeCut.Box) :=
  ∑ j ∈ Finset.range n, term P S θ α ρ h j q

def tail (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ)
    (ρ h : ℝ) (n : ℕ) (q : ShapeCut.Box) :=
  full P S θ α (logBox ρ h q) - finite P S θ α ρ h n q

lemma origin_eq (ρ h z x : ℝ) : logBox ρ h (0,0,z,x) = (ρ,h,z,x) := by
  simp [logBox]

lemma box_smooth (ρ h : ℝ) : ContDiff ℝ ∞ (logBox ρ h) :=
  (contDiff_const.mul contDiff_fst.exp).prodMk
    ((contDiff_const.mul contDiff_snd.fst.exp).prodMk contDiff_snd.snd)

lemma term_smooth (h₀ : Chosen P K S θ α) (hs : Profiles v P S)
    (hf : TorusFamily P) (hr : ρ ∈ P.I) (h z x : ℝ) (j : ℕ) :
    ContDiffAt ℝ ∞ (term P S θ α ρ h j) (0,0,z,x) := by
  have hh := ShapeSum.smooth_term h₀ hs hf hr j z x h
  rw [← origin_eq] at hh
  exact hh.comp _ (box_smooth ρ h).contDiffAt

lemma finite_tail (h₀ : Chosen P K S θ α) (hh : 0 < h) (ρ z x : ℝ) (n : ℕ) :
    ∃ m, tail P S θ α ρ h n =ᶠ[𝓝 (0,0,z,x)]
      fun q => ∑ i ∈ Finset.range m, term P S θ α ρ h (n+i) q := by
  obtain ⟨l,he,hl⟩ := ((local_finite h₀ hh ρ z x).and (eventually_ge_atTop n)).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hl
  have ht := (box_smooth ρ h).continuous.continuousAt (x := (0,0,z,x)) |>.tendsto
  rw [origin_eq] at ht
  refine ⟨m,?_⟩
  filter_upwards [ht.eventually he] with q hq
  change full P S θ α (logBox ρ h q) = ∑ i ∈ Finset.range (n+m), term P S θ α ρ h i q at hq
  rw [tail,hq,Finset.sum_range_add,finite,add_sub_cancel_left]

end Corner.ShapeTail
