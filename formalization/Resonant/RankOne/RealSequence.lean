module
public import Resonant.RankOne.Tests
public import Resonant.RankOne.Prepare

@[expose] public noncomputable section
namespace Corner.RankOne
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 380000
variable {N : ℕ} {d : Data N} {y : E N} {r C h : ℝ}
open Physical Nonlinear Folds Reduce Crossing Away Isolate
variable {B : Base N} {f g φ ψ : Field N} {u v w p q z : X B} {U F : Family N}
    {a b c k t ε s x : ℝ} {i j n : ℕ}
variable {ι : Type} {R : Regime ι} {H : ℕ → ℝ} {τ : ι → ℝ} {L A₀ : ℝ}
   {I : ι → ℕ} {V₁ P₁ Q₁ W₁ : ι → X B} {α β κ : ι → ℝ} {flat : Bool}
variable {D T m : ℝ} {V : Normal} {Ω : Set (E N)} {M : ℕ} {θ : ℝ}


open Corner.Germ
variable {J : ℕ → ℕ} {K H₀ δ p₀ : ℝ} {W : ℝ × ℝ → Field N}

lemma center_flat (hh : Down H) {y : ℕ × ℝ → ℝ} (hy : Cost (regime hh) true y) :
    SeqFlat H (fun j => y (j,0)) := by
  intro L _
  obtain ⟨p,hp⟩ := (short_iff.mp (hy L)).exists
  refine ⟨1,one_pos,?_⟩
  filter_upwards [hp] with j hj
  rw [one_mul]
  exact hj 0 (by rw [abs_zero]; exact Real.rpow_nonneg (hh.1 j).le _)

lemma Controlled.minimum_flat {hh : Down H} (hr : Controlled B U hh J K) :
    SeqFlat H (fun j => minimumG B U (J j) (H j) (H j^K) 0) :=
  center_flat hh (Morse.Rates.bottom_flat hr)

lemma Prepared.strips (hp : Prepared B U H J L A₀ c) (hr : Controlled B U hp.down J K)
    (hd : Scaled B U hp.down J (4*K)) :
    ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
      ∃ F W, RealStrip B U (H j) (J j) L A₀ c K T p F W := by
  filter_upwards [hp.rectangles hd,hp.tests hr] with T hr ht
  filter_upwards [hr,ht,hp.regular K] with p hr ht hg
  filter_upwards [hr,ht,hg] with j hr ht hg
  obtain ⟨F,W,h⟩ := hr
  exact ⟨F,W,h,hg,ht⟩

lemma Prepared.powers (hp : Prepared B U H J L A₀ c) :
    ∀ᶠ K : ℝ in atTop, Controlled B U hp.down J K ∧ Scaled B U hp.down J (4*K) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 hp.scales
  filter_upwards [hp.controlled,eventually_ge_atTop (b/4)] with k h hk
  exact ⟨h,hb _ (by linarith)⟩

theorem physical_strips (B : Base N) (hv : Calibrated V) (hD : Label B.d Ω)
    (hu : Reference V B.d Ω U) (hi : Isolated B.d U H L A₀ 1) :
    ∃ c J, Prepared B U H J L A₀ c ∧
      ∀ᶠ K : ℝ in atTop, Controlled B U hi.1 J K ∧ Scaled B U hi.1 J (4*K) ∧
        SeqFlat H (fun j => minimumG B U (J j) (H j) (H j^K) 0) ∧
        ∀ᶠ T : ℝ in atTop, ∀ᶠ p : ℝ in atTop, ∀ᶠ j in atTop,
          ∃ F W, RealStrip B U (H j) (J j) L A₀ c K T p F W ∧
            ∀ t : ℝ, |t| ≤ H j^p → let χ := realChart B U (J j) (H j) (H j^K) F W
            ContinueMode B.d U (H j) t χ ∧ Minimum B.d U (H j) t (H j^T) χ := by
  obtain ⟨c,J,hp⟩ := prepare B hv hD hu hi
  refine ⟨c,J,hp,?_⟩
  filter_upwards [hp.powers] with K h
  refine ⟨h.1,h.2,h.1.minimum_flat,?_⟩
  filter_upwards [hp.strips h.1 h.2] with T hT
  filter_upwards [hT] with p hp
  filter_upwards [hp] with j hj
  obtain ⟨F,W,hs⟩ := hj
  exact ⟨F,W,hs,fun _ ht => ⟨hs.continued ht,hs.minimum ht⟩⟩

end Corner.RankOne
