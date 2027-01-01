module
public import Resonant.ShapeCut.Terms

@[expose] public noncomputable section
namespace Corner.ShapeSum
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
open ShapeCut
variable {h₀ : Chosen P K S θ α}

def full (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ) (p : ShapeCut.Box) :=
  ∑' j, sumTerm P S θ α j p.1 p.2.1 p.2.2.1 p.2.2.2

def raw (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ)
    (ρ h z x : ℝ) :=
  2 * (ShapeCut.rad P (S 0) (ρ,x) z + full P S θ α (ρ,h,z,x))

def model (P : Revolution) (S : ℕ → Profile) (θ : Line) (α : ℕ → ℝ) (ρ : ℝ) : Cylinder :=
  { base P ρ with
    first := fun z x => ShapeCut.rad P (S 1) (ρ,x) z
    potential := raw P S θ α ρ }

lemma local_finite (h₀ : Chosen P K S θ α) (hh : 0 < h) (ρ z x : ℝ) :
    ∀ᶠ n in atTop, full P S θ α =ᶠ[𝓝 (ρ,h,z,x)]
      fun p => ∑ i ∈ Finset.range n, sumTerm P S θ α i p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (h₀.down.2.2.eventually (gt_mem_nhds (half_pos hh)))
  filter_upwards [eventually_ge_atTop k] with n hn
  filter_upwards [continuousAt_snd.fst.eventually (lt_mem_nhds (half_lt_self hh))] with p hp
  apply tsum_eq_sum
  intro i hi
  have ha : α i < p.2.1 := lt_trans (hk i (hn.trans (not_lt.mp (mt Finset.mem_range.mpr hi)))) hp
  have he := RefBuild.cut_off h₀.cut (((one_le_div (h₀.down.1 i)).mpr ha.le).trans (le_abs_self _))
  simp only [sumTerm,scaledTerm,he,zero_mul]

lemma smooth_profile (hf : TorusFamily P) (hg : Growing P.I m₀ F) (hr : ρ ∈ P.I) (z x h : ℝ) :
    ContDiffAt ℝ ∞ (fun q : ShapeCut.Box => ShapeCut.rad P F (q.1,q.2.2.2) q.2.2.1) (ρ,h,z,x) :=
  ((growth hf hg).reorder hr x z).comp (f := fun q : ShapeCut.Box => (q.1,q.2.2))
    (ρ,h,z,x) (contDiffAt_fst.prodMk contDiffAt_snd.snd)

lemma smooth_term (h₀ : Chosen P K S θ α) (hs : Profiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (j : ℕ) (z x h : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ShapeCut.Box => sumTerm P S θ α j p.1 p.2.1 p.2.2.1 p.2.2.2)
      (ρ,h,z,x) :=
  (((h₀.cut.2.1.contDiffAt.comp _ (contDiffAt_snd.fst.div_const (α j))).mul
    (contDiffAt_snd.fst.pow (j+1))).mul (smooth_profile hf (hs.data (j+1)) hr z x h))

lemma joint_raw (h₀ : Chosen P K S θ α) (hs : Profiles v P S) (hf : TorusFamily P)
    (hr : ρ ∈ P.I) (hh : 0 < h) (z x : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ShapeCut.Box => raw P S θ α p.1 p.2.1 p.2.2.1 p.2.2.2)
      (ρ,h,z,x) := by
  obtain ⟨n,hn⟩ := (local_finite h₀ hh ρ z x).exists
  have he : ContDiffAt ℝ ∞ (full P S θ α) (ρ,h,z,x) := by
    apply ContDiffAt.congr_of_eventuallyEq _ hn
    exact ContDiffAt.sum fun j _ => smooth_term h₀ hs hf hr j z x h
  exact contDiffAt_const.mul ((smooth_profile hf (hs.data 0) hr z x h).add he)

end Corner.ShapeSum
