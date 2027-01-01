module
public import Resonant.RealBounds.Joint

@[expose] public noncomputable section
namespace Corner.RealBounds
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne Mixed Turning
variable {ι : Type} {R : Regime ι} {σ x : ι → ℝ} {I : ι → ℕ} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {D : Set (E N)} {v : Normal}
  {H : ℕ → ℝ} {J : ℕ → ℕ} {p c K T L A₀ β q : ℝ} {F : ι → Family N} {W : ι → FieldsW N}
  {Φ : ℕ → Family N} {Ψ : ℕ → FieldsW N} {ξ : ι → E N}


structure JetBoundsAt (B : Base N) (U : Family N) (R : Regime ι) (σ x : ι → ℝ) (ξ : ι → E N)
    (I : ι → ℕ) (K : ℝ) (F : ι → Family N) (W : ι → FieldsW N) (n : ℕ) (i : ι) (A : ℝ) :
    Prop where
  z : ‖iteratedFDeriv ℝ n (coeff B U (R.h i)) (σ i,ξ i)‖ ≤ A
  e : ‖iteratedFDeriv ℝ n (errorField B U (R.h i)) (σ i,ξ i)‖ ≤ A
  b : ‖iteratedFDeriv ℝ n (eig B U R I i) (σ i)‖ ≤ A
  v : ‖iteratedFDeriv ℝ n (Function.uncurry (F i)) (σ i,ξ i)‖ ≤ A
  w : ‖iteratedFDeriv ℝ n (correct (F i) (W i) (R.h i)) ((σ i,x i),ξ i)‖ ≤ A
  g : ‖iteratedFDeriv ℝ n (alongG B U R I K i) (σ i,x i)‖ ≤ A

lemma jet_bounds (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U)
    (s : Sample B U R σ x I L A₀ K T p)
    (hp : panels B U R I K T p F W) (hs : ∀ᶠ i in R.l, ξ i ∈ B.d.closed) (n : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in R.l,
      JetBoundsAt B U R σ x ξ I K F W n i (C * R.h i ^ (-C)) := by
  obtain ⟨hz,he,hm⟩ := joint_time hv hl hu s.frame hp
    ((s.center.mono fun _ hi => hi.1).and hs) n
  filter_upwards [limit hz,limit he,limit (s.frame.eigen n),limit hm,limit (joint_correct s hp hs n),
    limit (s.response n)] with C hz he hb hm hw hg
  filter_upwards [hz,he,hb,hm,hw,hg] with i a b c d e f
  exact ⟨a,b,c,d,e,f⟩

def Site (N : ℕ) := ((ℕ × ℝ) × ℝ) × E N

abbrev sampleSpace (B : Base N) (hh : Down H) (p T : ℝ) :=
  across (boxes (window hh p) T) (fun _ => B.d.closed)

def sampleTime (s : Site N) := s.1.1.2
def sampleX (s : Site N) := s.1.2
def sampleIndex (s : Site N) := s.1.1.1

structure DataOn (B : Base N) (U : Family N) (hh : Down H) (J : ℕ → ℕ)
    (L A₀ K T p : ℝ) (Φ : ℕ → Family N) (Ψ : ℕ → FieldsW N) : Prop where
  frame : FrameBounds B U (window hh p) Prod.snd (label J) L A₀
  small : Tendsto (curve B U H J K) (window hh p).l (𝓝 0)
  power : 5*K < T
  panels : ∀ᶠ i in atTop, Panel B U (J i) (H i) K T p (Φ i) (Ψ i)

variable {hh : Down H}

lemma data_on (s : FamilyBounds B U H J L A₀ c K T q β p Φ Ψ)
    (hf : FrameBounds B U (window hh p) Prod.snd (label J) L A₀)
    (ht : Tendsto (curve B U H J K) (window hh p).l (𝓝 0)) (hT : 5*K < T) :
    DataOn B U hh J L A₀ K T p Φ Ψ := by
  refine ⟨hf,ht,hT,?_⟩
  filter_upwards [s.strips,boxes_iff.mp (joint_events hf)] with i hi hj
  exact ⟨fun t ht => hj t (abs_le.mpr ht),fun _ hz => hi.data.graph
    ((abs_le.mpr hz.1).trans hi.room.le) (abs_le.mpr hz.2)⟩

lemma DataOn.bounds (s : DataOn B U hh J L A₀ K T p Φ Ψ)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) (n : ℕ) :
    ∀ᶠ C : ℝ in atTop, ∀ᶠ i in (sampleSpace B hh p T).l,
      JetBoundsAt B U (sampleSpace B hh p T) sampleTime sampleX Prod.snd (J ∘ sampleIndex) K
        (Φ ∘ sampleIndex) (Ψ ∘ sampleIndex) n i (C * H (sampleIndex i) ^ (-C)) := by
  have ht : Tendsto (fun i : Site N => i.1.1) (sampleSpace B hh p T).l (window hh p).l :=
    (boxes_fst (window hh p) T).comp (range_fst _ _)
  have he : Tendsto sampleIndex (sampleSpace B hh p T).l atTop :=
    (boxes_fst (centers hh) p).comp ht
  have h : Sample B U (sampleSpace B hh p T) sampleTime sampleX (J ∘ sampleIndex) L A₀ K T p := by
    refine ⟨s.frame.pull ht (fun _ => rfl),s.small.comp ht,s.power,?_⟩
    apply over_iff.mpr
    apply boxes_iff.mpr
    apply boxes_iff.mpr
    exact Eventually.of_forall fun _ _ ha _ hb _ _ => ⟨abs_le.mp ha,abs_le.mp hb⟩
  exact jet_bounds (ξ := Prod.snd) hv hl hu h (he.eventually s.panels)
    (over_iff.mpr (Eventually.of_forall fun _ _ hz => hz)) n


lemma DataOn.jets (s : DataOn B U hh J L A₀ K T p Φ Ψ)
    (hv : Calibrated v) (hl : Label B.d D) (hu : Reference v B.d D U) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, RealJetBounds B.d.Ω (H i) T p
      (basePath B.d U (charts B U H J K Φ Ψ i)) n (C*(H i)^(-C)) := by
  obtain ⟨C,hc,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (s.bounds hv hl hu n)).exists
  obtain ⟨z,hz⟩ := B.ok.interior_nonempty
  have hz' : z ∈ B.d.closed := subset_closure hz
  refine ⟨C,hc,?_⟩
  filter_upwards [boxes_iff.mp (boxes_iff.mp (over_iff.mp h))] with i hi
  have h₀ := (abs_zero (α := ℝ)).le.trans (Real.rpow_nonneg (hh.1 i).le T)
  dsimp only [RealJetBounds,basePath]
  refine ⟨constant ?_,constant ?_,constant ?_,constant ?_,constant ?_,constant ?_⟩
  · exact fun y hy => (hi _ (abs_le.mpr hy.1) 0 h₀ _ hy.2).z
  · exact fun y hy => (hi _ (abs_le.mpr hy.1) 0 h₀ _ hy.2).e
  · exact fun y hy => (hi _ (abs_le.mpr hy) 0 h₀ z hz').b
  · exact fun y hy => (hi _ (abs_le.mpr hy.1) 0 h₀ _ hy.2).v
  · exact fun y hy => (hi _ (abs_le.mpr hy.1.1) _ (abs_le.mpr hy.1.2) _ hy.2).w
  exact fun y hy => (hi _ (abs_le.mpr hy.1) _ (abs_le.mpr hy.2) z hz').g

end Corner.RealBounds
