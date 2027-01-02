module
public import Resonant.Minimum.Center
public import Resonant.Control.Window

@[expose] public noncomputable section
namespace Corner.Minimum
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
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}
variable {κ θ β : ℝ} {σ : ℕ → ℝ}
open Slope
variable {g₁ y₁ c₁ G₁ : ℕ → Controls → Line} {hh : Down p.H}

abbrev Fits (B : Base N) (p : Pulses N) (A₀ : Past N) (Ξ : ℕ → Controls → ScalarChart N)
    (γ κ T₀ pwr β : ℝ) (hh : Down p.H) :=
  Room B (indexed hh ControlLine) p.L γ κ T₀ pwr β (Function.uncurry (pulsePath p B.d A₀ Ξ))

variable (hw : Fits B p A₀ Ξ γ κ T₀ pwr β hh)
include hw

lemma core_origin : CoreOrigin B p A₀ Ξ κ hh := by
  let R := indexed hh ControlLine
  have ht : Tendsto (fun z : Control.Point => (z,(0:ℝ))) R.l (during R pwr).l := by
    intro s hs
    change ∀ᶠ z in R.l, (z,(0:ℝ)) ∈ s
    filter_upwards [RankOne.over_iff.mp (show ∀ᶠ z in (during R pwr).l, z ∈ s from hs),R.pos]
      with z hz hp
    exact hz 0 (abs_le.mp (by rw [abs_zero]; exact Real.rpow_nonneg hp.le _))
  have hc := ((continuous_fst.fst.tendsto _).comp hw.origin).comp ht
  unfold CoreOrigin Origin
  refine hc.congr' ?_
  refine Eventually.of_forall fun z => ?_
  simp only [Function.comp_apply,Directional.start,pars,Function.uncurry_def,pulsePath,alongControl,
    FiniteMean.move_zero,Control.point,param]
  rfl

lemma equality :
    ∀ᶠ i in atTop, ∀ r u, Box r → Box u → ∀ᶠ a in 𝓝 (0:ℝ),
      ∀ t ∈ timeBox (p.H i) pwr, (Ξ i (move r u a)).m t =
        objective B p A₀ Ξ κ i (move r u a) t := by
  obtain ⟨c,hc,hu⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  filter_upwards [indexed_iff.mp (hw.ready hc hu)] with i hi r u hr hu
  filter_upwards [hi (⟨r,hr⟩,⟨u,hu⟩)] with a ha t ht
  exact (ha t ht).complete.minimum

lemma match_at_zero : Matches B p A₀ Ξ κ := by
  filter_upwards [equality hw] with i hi r u hr hu
  filter_upwards [hi r u hr hu] with a ha
  have hp := Real.rpow_pos_of_pos (hh.1 i) pwr
  exact Eventually.mono (Icc_mem_nhds (neg_lt_zero.mpr hp) hp) ha

lemma objective_jets (n : ℕ) :
    Directional.Tame (indexed hh ControlLine) pwr n
      (Control.along (objective B p A₀ Ξ κ)) :=
  ((hw.span κ n).pow 2).mul ((hw.params κ n).map
    ((ScalarModel.form (X B)).reg ScalarModel.f_reg) hw.origin)



omit hw in
lemma smaller (hh : Down p.H) (pwr : ℝ) :
    ∀ᶠ i in atTop, ∀ t ∈ timeBox (p.H i) (pwr+1), timeBox (p.H i) pwr ∈ 𝓝 t := by
  filter_upwards [hh.2.2.eventually (gt_mem_nhds zero_lt_one)] with i hi t ht
  have hs := Real.rpow_lt_rpow_of_exponent_gt (hh.1 i) (show p.H i < 1 from hi)
    (show pwr < pwr+1 by linarith)
  have he := abs_lt.mp ((abs_le.mpr ht).trans_lt hs)
  exact Icc_mem_nhds he.1 he.2

lemma on_interval : Control.Interval hh (pwr+1) (fun i r => (Ξ i r).m) := by
  let R := indexed hh ControlLine
  have hs : ∀ᶠ i in R.l, MapsTo id (times R (pwr+1) i) (times R pwr i) := by
    apply indexed_iff.mpr
    filter_upwards [smaller hh pwr] with i hi j t ht
    exact mem_of_mem_nhds (hi t ht)
  intro n
  have h := (objective_jets hw n).pull (times_compact R (pwr+1)) continuous_id hs
  apply h.congr
  apply indexed_iff.mpr
  filter_upwards [smaller hh pwr,equality hw] with i hi hj j
  filter_upwards [hj _ _ j.1.2 j.2.2] with a ha t ht
  exact Eventually.mono (hi t ht) ha


end Corner.Minimum
