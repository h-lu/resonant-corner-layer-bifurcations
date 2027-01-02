module
public import Resonant.StaticRoot.Fit

@[expose] public noncomputable section
namespace Corner.StaticRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Isolate
open JetEnergy BandTransfer Coverage
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {a b c h t K L L₀ J T S d ε : ℝ} {I : Set ℝ} {x y : E k}
  {F G : E k → E k} {Φ : E k → ℝ} {e : Fin k → Packet r} {A : ChartData B k}
  {ι : Type} {R : Regime ι} {α θ δ : ι → ℝ} {S₀ : ι → Set ℝ}
  {A₀ : ι → ChartData B k} {e₀ : ι → Fin k → Packet r}

lemma input (H : TubeChart.Assembly v B.d D U P M β.field) :
    ∃ S, BandTransfer.Input v D U P M β S := by
  obtain ⟨S,A⟩ := ExtractWave.pullback (β₀ := β) H
  have F : FrameMatch.Forward β U v D P M S := PacketTrial.forward H A.pos.le
  have G : Setting β U (density N) := PacketTrial.setting H
  refine ⟨S,A.calibrated,A.models,G,A.pos,fun hL hw =>
    DirectTransfer.compared A G (F.outgoing A) hL hw,?_⟩
  intro ι R k α θ L hL hw f hf
  obtain ⟨e,g,he⟩ := F.linear A G hL hw hf
  exact ⟨e,he.aligned (PacketTests.products H A.pos.le hL hw he)⟩

def Good (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) (α θ : ι → ℝ)
    (k : ℕ) (d : ℝ) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, ∀ e : Fin k → Packet r, MFrame v M (R.h i) (levels α θ i) e →
    Fits v M (R.h i) e d (R.h i ^ K)

lemma close (H : BandTransfer.Input v D U P M β S)
    (hL : 0 < L) (hw : BandTransfer.Valid R v M S L k α θ)
    (hc : ∀ᶠ i in R.l, Corner.Covers v M (R.h i) (α i) (θ i) J)
    (hg : Good R v M α θ k d) (K : ℝ) :
    ∀ᶠ i in R.l, ∃ u, Solves B.d (R.h i) u ∧ SupLE B.d (u - U (R.h i)) (R.h i ^ K) := by
  obtain ⟨n,hn⟩ := exists_nat_gt J
  have hv : ∀ᶠ i in R.l, BandTransfer.cover R v M α θ n i := by
    filter_upwards [hc,R.scale] with i hi hp
    exact cover_mono hp.1 hp.2 (show J ≤ (n:ℝ)+1 by linarith) hi
  obtain ⟨a,ha⟩ := (H.compare hL hw).gaps n
  obtain ⟨T,A₀,G⟩ := charts (R := R) (k := k) (S₀ := levels α θ) (a := a) H.setting H.pos
    ((hv.and (under_iff.mp ha)).mono (fun _ hi => hi.2 hi.1))
  obtain ⟨L₀,hs⟩ := G.slices
  obtain ⟨e₀,he⟩ := H.align hL hw _ (hs.mono fun _ hi => StaticFrames.from_slice hi)
  apply G.close (d := d) _ K
  refine jets G (v := v) (M := M) (e₀ := e₀) ?_ (fun J => ?_)
  · intro J
    have htest (a : ℝ) : ∀ᶠ i in R.l, FieldEnergy.Tested v B U β (density N) M (R.h i)
        ((A₀ i).basis 0) (e₀ i) (R.h i ^ a) := by
      filter_upwards [he.entries a,under_iff.mp (he.test n a),hv] with i hh ht hi
      exact ⟨hh,ht hi⟩
    refine (FieldEnergy.match_energy H.calibrated H.models G.jets ?_ htest J).mono
      (fun _ hi => hi.1)
    filter_upwards [he.basis,hc,R.pos] with i hf hx hp
    exact ⟨hf,PacketMaps.covers_null hp hx⟩
  filter_upwards [he.basis,hg J] with i hf ht
  exact ht _ hf

end Corner.StaticRoot
