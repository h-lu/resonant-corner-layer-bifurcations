module
public import Resonant.Reference.FiniteJet
public import Resonant.Reference.Gate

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

variable {f g u w : Family N} {a b c L M : ℝ} {o : Option (Fin N)} {ι : Type}
variable {A B D : ℝ} {l : ℕ} {F G : ℕ → Family N} {θ : Line}

def taper (θ : Line) (a : ℝ) : Family N := fun h _ => θ (h/a)
def thetaD (θ : Line) : Line := fun x => x * deriv θ x

lemma taper_log (hθ : ContDiff ℝ ∞ θ) (a : ℝ) :
    actD none (taper θ a : Family N) = taper (thetaD θ) a := by
  ext h x
  have hh := ((hθ.differentiable (by simp) (h/a)).hasDerivAt.comp h
    ((hasDerivAt_id' h).div_const a))
  refine (congrArg (h * ·) hh.deriv).trans ?_
  unfold taper thetaD
  ring

lemma taper_bound (K : Set (E N)) (hθ : ContDiff ℝ ∞ θ) (k : ℕ) :
    ∃ C > 0, ∀ a h : ℝ, 0 < h → h ≤ a → FiniteJet K h k C (taper θ a) := by
  induction k generalizing θ with
  | zero =>
    obtain ⟨A,hA⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hθ.continuous.continuousOn
    refine ⟨|A|+1,by positivity,fun a h hh ha => ⟨fun x _ => ?_,fun _ _ => ?_⟩⟩
    · exact hθ.contDiffAt.comp (f := fun z : ℝ × E N => z.1/a) (h,x)
        (contDiffAt_fst.div_const _)
    have hp := hh.trans_le ha
    exact (hA (h/a) ⟨div_nonneg hh.le hp.le,(div_le_one hp).mpr ha⟩).trans
      ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
  | succ k ih =>
    obtain ⟨A,hA,h1⟩ := ih hθ
    have hd : ContDiff ℝ ∞ (thetaD θ) :=
      contDiff_id.mul (contDiff_iff_contDiffAt.mpr fun _ =>
        (hθ.contDiffAt.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
    obtain ⟨B,hB,h2⟩ := ih hd
    refine ⟨max A B,lt_max_of_lt_left hA,fun a h hh ha =>
      ⟨(h1 a h hh ha).mono (le_max_left ..),fun o => ?_⟩⟩
    cases o with
    | none =>
      rw [taper_log hθ]
      exact (h2 a h hh ha).mono (le_max_right ..)
    | some i =>
      rw [show actD (some i) (taper θ a) = 0 by ext; unfold taper; simp [df,actD]]
      exact (jet_zero K h k).mono (le_max_of_le_left hA.le)

lemma taper_off (hc : Cut θ 1) (ha : 0 < a) (hh : a < h) (f : Family N) :
    (0 : Family N) =ᶠ[𝓝 h] taper θ a * f := by
  filter_upwards [lt_mem_nhds hh] with t ht
  ext
  have hh' : 1 ≤ |t/a| := ((one_le_div ha).mpr (le_of_lt ht)).trans (le_abs_self _)
  simp [taper,cut_off hc hh']

lemma taper_on (hc : Cut θ 1) (a : ℝ) (f : Family N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ((taper θ a : Family N) * f) h = f h := by
  have he : Tendsto (fun h : ℝ => h/a) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id (x := (0:ℝ))).div_const a).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [he.eventually hc.2.2.1] with h hh
  ext
  simp [taper,hh]

end Corner.RefBuild
