module
public import Resonant.Reference.RateError

@[expose] public noncomputable section
namespace Corner.RefBuild
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N : ℕ} {d : Data N} {x y : E N} {r C h : ℝ}
open NormalODE
variable {O S K : Set (E N)} {U V Y Z : E N → Line} {m n : ℤ}
    {p q ρ : Field N} {s σ t : ℝ} {v : Normal} {i j k : ℕ}

variable {A B : Line} {a b c : ℝ} {γ δ : Field N} {W : Coeff N} {l : ℕ}
variable {L : ℝ} {f g : Family N}
open Outside Physical
variable {η χ : Line} {T : Collar d} {z n' : E N}
namespace Layout
variable (P : Layout d)

lemma leading_nice (hd : Geometry d) : Nice (rim d P.b) P.leadingHead := by
  filter_upwards [RefBuild.small] with h hh x hx
  have hs := P.rim_off hd hx
  have hf : ContDiffAt ℝ ∞ (amplitude d P.η P.χb) x :=
    P.wall.amplitude_reg hd P.eta P.short P.cut _ hs
  have hg := (P.phase_ok hd).scale x hs
  have he : ContDiffAt ℝ ∞ (fun z : ℝ × E N => eps z.1) (h,x) :=
    contDiffAt_fst.rpow_const_of_ne hh.1.ne'
  exact (he.mul (hf.comp (f := Prod.snd) (h,x) contDiffAt_snd)).mul
    (((hg.comp (f := Prod.snd) (h,x) contDiffAt_snd).div he (eps_pos hh.1).ne').neg.exp)

end Layout

lemma upgrade_weight (hd : Geometry d) (C : ℝ) (hC : 0 < C) :
    ∃ B > 0, ∀ h ∈ Ioo (0:ℝ) 1, ∀ x ∈ d.closed,
      C*h^3 ≤ B*h^3/(h+|d.q x|) := by
  obtain ⟨Q,hQ⟩ := hd.compact.exists_bound_of_continuousOn
    (show ContinuousOn d.q d.closed from fun _ hx =>
      (hd.gap_smooth _ hx).continuousAt.continuousWithinAt)
  refine ⟨C*(1+|Q|),by positivity,fun h hh x hx => ?_⟩
  have ht := hh.1
  rw [le_div_iff₀ (by positivity),mul_right_comm C (1+|Q|)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add hh.2.le ((hQ _ hx).trans (le_abs_self _))) (by positivity)

def AtWall (d : Data N) (χ : Line) (b : ℝ) (f : Family N) :=
  ∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ),
    ∀ z ∈ frontier d.Ω, ∀ n, Outward d.Ω z n → ∀ s ∈ Ico 0 b,
      let x := z - s • n
      |logD i (fun a => f a x - d.m x - boundaryTerm d χ a z n s) h| ≤
        C*h^3/(h+|d.q x|)

def Far (d : Data N) (b : ℝ) := {x ∈ d.closed \ d.strip | b ≤ bdryDist d x}

def AwayError (d : Data N) (b : ℝ) (f : Family N) :=
  ∀ i : ℕ, ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x ∈ d.closed \ d.strip,
    b ≤ bdryDist d x →
      |logD i (fun a => f a x - d.m x) h| ≤ C*h^3/(h+|d.q x|)

lemma away_error (hd : Geometry d) (he : Est (Far d b) L 3 (f - fixed d.m)) :
    AwayError d b f := by
  intro i
  obtain ⟨C,hC,hb⟩ := (he.logs i).size
  obtain ⟨B,hB,hu⟩ := upgrade_weight hd C hC
  refine ⟨B,hB,?_⟩
  filter_upwards [RefBuild.small,hb] with h hh hb x hx hx'
  have ht := hb x ⟨hx,hx'⟩
  rw [Real.rpow_ofNat] at ht
  exact ht.trans (hu _ hh _ hx.1)

lemma Layout.at_wall (P : Layout d) (hd : Geometry d)
    (he : Est (rim d P.b) L 3 (f - (fixed d.m + P.leadingHead))) :
    AtWall d P.χb P.b f := by
  intro i
  obtain ⟨C,hC,hb⟩ := (he.logs i).size
  obtain ⟨A,hA,ha⟩ := P.head_error hd i
  obtain ⟨B,hB,hu⟩ := upgrade_weight hd (C+A) (add_pos hC hA)
  refine ⟨B,hB,?_⟩
  filter_upwards [RefBuild.small,hb,he.smooth,P.leading_nice hd] with h hh hb hs hh' z hz n hn s ht
  let x := z - s • n
  have hx : x ∈ rim d P.b := P.ray_in hd hz hn ht
  have hg := at_h (hs _ hx)
  have hf := at_h (hh' _ hx)
  have hw : ContDiffAt ℝ ∞ (fun t => boundaryTerm d P.χb t z n s) h := by
    rw [P.boundary_eq]
    exact (Modes.wave _ le_rfl _).eMode_diff hh.1 _ _
  have h1 := hb _ hx
  rw [Real.rpow_ofNat] at h1
  refine le_trans ?_ (hu _ hh x hx.1)
  have heq : (fun t => f t x - d.m x - boundaryTerm d P.χb t z n s) =
      fun t => (f - (fixed d.m + P.leadingHead)) t x +
        (P.leadingHead t x - boundaryTerm d P.χb t z n s) := by
    ext
    simp only [Pi.sub_apply,Pi.add_apply,fixed]
    ring
  change |logD i (fun t => f t x - d.m x - boundaryTerm d P.χb t z n s) h| ≤ _
  rw [heq,log_add hg (hf.sub hw),log_sub hf hw,add_mul]
  exact (abs_add_le ..).trans (add_le_add h1 (ha h hh.1 z hz n hn s ht))

end Corner.RefBuild
