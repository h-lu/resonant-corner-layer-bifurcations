module
public import Resonant.Envelope.Data

@[expose] public noncomputable section
namespace Corner.Envelope
open Set Filter Topology Metric MeasureTheory TopologicalSpace NormalODE
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {F G U V : ℝ → Line} {f g u a : Line} {v : Normal} {M : Cylinder}
  {k j i n m : ℕ} {r h s t z x y b C : ℝ} {l q : ℤ}


open Physical Outside

lemma first_symbol {d : Data 2} {D : Set (E 2)} (hv : Calibrated v) (hd : Geometry d)
    (hD : Label d D) (hm : PlaneModel v d D M) :
    Symbolic 2 (fun x z => M.first z x) := by
  obtain ⟨T,W,U,hw,hf⟩ := RefBuild.preliminary_exists hd hv hD
  have hu : Reference v d D U :=
    ⟨hf.smooth,hf.flat,hf.weights hd hw,⟨RefBuild.central T W,hf.expansion hd hD hw⟩,
      hf.composite hd hv hD hw⟩
  have he := (hm.2.2.2.2.2 D hD Subset.rfl U hu).1 _ (hf.expansion hd hD hw)
  have H := Strip.frame hm.1
  have hp : Both univ 2 (RefBuild.central T W 1 ∘ M.γ) := by
    intro σ hσ
    apply RefBuild.pull_symbol ((hw.centered hd 1) σ hσ) isOpen_univ
    · exact fun _ _ => H.ga.contDiffAt
    intro x _
    have hx : M.γ x ∈ D := hm.2.2.2.1 ▸ mem_range_self x
    exact (T.near hd (hD.1 hx)).self_of_nhds
  have ha : Positive univ M.a := ⟨fun _ _ => H.sm.contDiffAt,fun _ _ => H.pos _⟩
  have ha' := hp.dilate isOpen_univ ha
  refine ⟨?_,fun x => funext fun z => hm.1.2.2.2.2.2.2.2.1 z x⟩
  rw [show (fun x z => M.first z x) = NormalODE.stretch (RefBuild.central T W 1 ∘ M.γ) M.a by
    funext x z; exact he z x 0]
  exact ha'

lemma time_symbol : Symbolic 1 (row id) := by
  refine ⟨fun σ hσ => ?_,fun _ => rfl⟩
  have ht : NormalODE.Symbol univ σ 1 (time ℝ) := by
    refine ((cap_symbol univ hσ 1).by_coeff (p := fun _ => σ)
      (fun _ _ => contDiffAt_const) isOpen_univ).agree isOpen_univ hσ (time_order hσ).reg ?_
    filter_upwards [eventually_gt_atTop (2:ℝ)] with t ht x _
    change Side σ at hσ
    simp [time,coeff,cap,hσ.twice,step_high _ ht.le]
  exact ht

lemma Pulse.times (hf : Pulse F) : Pulse (fun x z => z * F x z) := by
  simpa [row,Pi.mul_def,mul_comm] using hf.mul time_symbol


end Corner.Envelope
