module
public import Resonant.ChartDomain.Jets

@[expose] public noncomputable section
namespace Corner.ChartDomain
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}
variable {l : ℕ} {P₀ : Feet N l} {𝓜 : Fin l → Cylinder} {β : Field N} {j k : Fin l}
  {ι : Type} {R₀ : Away.Regime ι} {w₀ : ι → Slot} {n : ℕ} {S : Meridian.Scale}
open TubeChart
variable {ε η L c₀ : ℝ} {x₀ y₀ : E N} {X₀ : Slot → E N}
open Mixed Away
variable {Z₀ : Type} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀]
  {F : E N → Z₀} {f : ι → E N → Z₀} {b₀ : Bool}


lemma at_congr {W₀ : Type} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
    {a b : ι → W₀} {g : ι → W₀ → Z₀}
    (hf : Mixed.Path R₀ a b₀ n g) (he : b =ᶠ[R₀.l] a) : Mixed.Path R₀ b b₀ n g := by
  have hr := (hf.reg.and he).mono fun i hi =>
    (show ContDiffAt ℝ ∞ (g i) (b i) by rw [hi.2]; exact hi.1)
  have hc : Cost R₀ b₀ (fun i => g i (b i)) := hf.val.congr (he.mono fun i hi => congrArg (g i) hi)
  induction n generalizing g with
  | zero => exact ⟨hr,hc⟩
  | succ n ih =>
    refine ⟨hr,hc,fun v hv => ?_⟩
    have ht := hf.next hv
    exact (ih ht ((ht.reg.and he).mono fun i hi => by rw [hi.2]; exact hi.1)
      (ht.val.congr (he.mono fun i hi => congrArg (step g v i) hi))).test

lemma compression (hm : Strip.Frame M) (hw : ∀ᶠ i in R₀.l, w₀ i ∈ box ε) (n) :
    Mixed.Path R₀ w₀ false n (fun i => compress M (R₀.h i)) := by
  have ha := JetPull.compact (compact_box ε)
    (f := fun p : Slot => p.1 / M.a p.2.1)
    (fun p _ => contDiffAt_fst.div (hm.sm.contDiffAt.comp _ contDiffAt_snd.fst) (hm.pos _).ne') hw n
  have hb := JetPull.compact (compact_box ε) (f := Prod.snd) (fun _ _ => contDiffAt_snd) hw n
  have hh : Cost R₀ false (fun i => (R₀.h i)⁻¹) := by
    simpa only [Real.rpow_neg_one] using Cost.power R₀ (-1)
  apply ((ha.mul (Run.fixed hh)).prod hb).congr
  exact Eventually.of_forall fun i => Eventually.of_forall fun p => by
    simp [compress,div_eq_mul_inv]
    ring

def Zone (R : Regime ι) (w : ι → Slot) :=
  ∀ᶠ i in R.l, |(w i).1| ≤ 2 * Rlog (R.h i) ∧
    (w i).2 ∈ Icc (0:ℝ) period ×ˢ Icc (0:ℝ) period

lemma Zone.band (hz : Zone R₀ w₀) : JetPull.Tube R₀ w₀ := hz.mono fun _ h => h.1

lemma Width.scaled (H : Width δ Y M β ε) (hz : Zone R₀ w₀)
    (hf : Mixed.Path R₀ w₀ b₀ n (fun i => f i ∘ place M (tube δ Y) (R₀.h i))) :
    Mixed.Path R₀ (fun i => place M (tube δ Y) (R₀.h i) (w₀ i)) b₀ n f := by
  let w := fun i => CylinderOp.scalePoint M (R₀.h i) (w₀ i)
  have hw : ∀ᶠ i in R₀.l, w i ∈ box ε ∧ |(w i).1| < ε := by
    filter_upwards [hz,R₀.down.eventually H.fit] with i hi ht
    have hh := ht.inner (w₀ i) hi.1
    exact ⟨⟨abs_le.mp hh.le,hi.2⟩,hh⟩
  have hc := compression H.frame (hw.mono fun _ h => h.1) n
  have he : (fun i => compress M (R₀.h i) (w i)) =ᶠ[R₀.l] w₀ :=
    (R₀.down.eventually H.fit).mono fun _ h => compact_expand h.valid _
  apply H.descend hw
  apply (JetPull.chain (at_congr hf he) hc).congr
  filter_upwards [R₀.down.eventually H.fit] with i hi
  exact Eventually.of_forall fun p => by simp [place,expand_compact hi.valid]


end Corner.ChartDomain
