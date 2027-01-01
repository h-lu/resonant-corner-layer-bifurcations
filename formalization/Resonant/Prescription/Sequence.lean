module
public import Resonant.Prescription.Select

@[expose] public noncomputable section
namespace Corner.Prescription
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace Turning
open scoped RealInnerProductSpace
variable {N : ℕ} {d : Data N} {D : Set (E N)} {p : Pulses N}
  {i j n k M : ℕ} {a b c ρ r s t x y z H δ η ε L A B R T K θ σ : ℝ}
  {v : Normal} {U V : Family N} {f g m w : Line} {χ : ScalarChart N} {P : Chart N}
  {ι : Type} {l : Filter ι}

variable {γ d₀ J₂ p₀ : ℝ} {A₀ : Past N} {w₀ : Windows}
  {I J : ℕ → ℕ} {Y : Set (Field N)} {X : ℕ → Controls → ScalarChart N}
  {F : ℕ → Controls → ℝ → ℂ → ℂ} {e : ℕ → ℝ} {P₀ : Code → ℕ → Chart N}
  {g₀ : Code → Field N} {u : Code → Controls}

def scaledChart (p : Pulses N) (X : ℕ → Controls → ScalarChart N)
    (F : ℕ → Controls → ℝ → ℂ → ℂ) (R ε : ℝ) (J : ℕ → ℕ) (u : Code → Controls)
    (q : Code) (j : ℕ) :=
  chart (X (J j) (u q)) (F (J j) (u q)) ((p.H (J j))^R)
    (center q j) (kind q j) (ε*p.nu (J j))

structure Selected (d : Data N) (D : Set (E N)) (U : Family N) (p : Pulses N)
    (a B : ℝ) (M : ℕ) (w : Windows) (J I : ℕ → ℕ) (u : Code → Controls)
    (P : Code → ℕ → Chart N) : Prop where
  mono : StrictMono J
  scales : w.H = p.H ∘ J
  bound : w.B = B
  order : w.M = M
  cont : Continuous u
  box : ∀ z, Box (u z)
  count : ∀ j, Count d (w.H j) (U (w.H j)) (Iio (-((w.H j)^p.L))) (I j)
  diagram : Prescribed d D w (meanMap p d u) I a P
  isolated : IsolatedTrue d w (meanMap p d u) P p.L

theorem select (hd : Geometry d) (ha : 0 < a) (hf : PulseFamily d D U γ ρ Y p)
    (hw : (pulsed p ε r B M).valid) (hi : AlignedCounts d U p A₀ I)
    (hr : Responses p d a d₀ J₂ r X) (ht : Interpolate p X a ε) (he : Tendsto e atTop (𝓝 0))
    (hscalar : ∀ i, 0 ≤ e i ∧ ∀ v, Box v →
      let V := adjusted p d A₀ i v
      ScalarWindow (p.dataAt d v) D V B M 0 (p.H i) p.L γ T r (e i) (X i v) ∧
      GraphSpectrum (p.dataAt d v) V (p.H i) p.L T r R (X i v) (F i v)) :
    ∃ w J I u P, Selected d D U p a B M w J I u P := by
  have hh : Down p.H := hw.1
  obtain ⟨b,hb,hb'⟩ := allowance (p := p) ha hh
  obtain ⟨J,hJ,h⟩ := extraction_forall_of_eventually (fun j => ready hw hi hr he (hb' j).1)
  obtain ⟨V,hV,hv⟩ := ht
  let u : Code → Controls := V ∘ extend J
  let P := scaledChart p X F R ε J u
  let w := restrictWin (pulsed p ε r B M) J (r+1)
  have hp : 0 < r := hw.2.2.1
  have hvalid : w.valid := valid_restrict hw hJ (by positivity : 0 < r+1)
    (fun j => (h j).1) (fun j => (h j).2.1)
  have hc : Continuous u := hV.comp (extend_cont J)
  have hbox (z) : Box (u z) := (hv _).1
  have hboth (q : Code) (j : ℕ) :
      Diagram (d.mean (meanMap p d u q)) D B M 0 (w.H j) ((w.H j)^w.power)
        (center q j) (kind q j) (w.δ j) a (accuracy a (3*b j)) (I (J j)) (P q j) ∧
      ∀ t : ℝ, |t| ≤ (w.H j)^w.power → ∀ x, root (center q j) (kind q j) (w.δ j) t x →
        OnlyLevel (d.mean (meanMap p d u q)) (timeH (w.H j) t) ((P q j).lift t x)
          ((w.H j)^p.L/3) ((P q j).level t x) := by
    obtain ⟨hs,hs',hy,_,h₁⟩ := h j
    obtain ⟨hn,h₀⟩ := h₁ _ (hbox q)
    obtain ⟨hsw,hg⟩ := (hscalar _).2 _ (hbox q)
    have hd' := Means.mean_geometry hd (hf.2.2.1 _ (hbox q)).1
    have hu : Targets p X a ε (extend J q) (u q) (J j) := (hv _).2.1 _
    obtain ⟨h₁,h₂,h₃⟩ := hb' j
    have hh' := window hd' (hh.1 _) ha hsw hg hn hu (schedule_code hvalid q j).pos
      hs hs' hy h₁.le h₂ h₃ h₀
    simp only [center,kind,extend_apply hJ] at hh'
    exact hh'
  refine ⟨w,J,I ∘ J,u,P,hJ,rfl,rfl,rfl,hc,hbox,fun j => (h j).2.2.2.1,
    ⟨hvalid,fun j => accuracy a (3*b j),?_,?_,fun z j => (hboth z j).1⟩,
    fun z j => (hboth z j).2⟩
  · intro j
    have hh' := (hb' j).1
    exact (show 0 ≤ 3*b j by positivity).trans (accuracy_le ha (by positivity))
  simpa only [accuracy,mul_zero] using (hb.const_mul 3).const_mul (1 + a + 3*loss a)


lemma positive_speed (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (ha : AlphaRange v d D a) : 0 < a := by
  obtain ⟨x,hx,h⟩ := ha.1
  exact (mul_pos hv.2.2.2.2.1 (Real.rpow_pos_of_pos
    (hd.2.2.2.2.2.2.2.1 x (hl.1 hx)) _)).trans_le h

theorem selected (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hne : D.Nonempty) (hU : Reference v d D U) (hr : ρ < d.r₀)
    (hf : PulseFamily d D U γ ρ Y p) (hL : 0 < p.L) (hγ : 0 < γ)
    (hm : FrozenMatch v p d D A₀) (ha : AlphaRange v d D a)
    (hw : PulseWindows p d D A₀ X a d₀ J₂ γ p₀ B T M) :
    ∃ w J I u P, Selected d D U p a B M w J I u P := by
  obtain ⟨r,_,ε,_,hw,_,hresp,_,ht,_,R,_,F,_,e,he,hs⟩ := hw
  obtain ⟨I,hI⟩ := aligned_counts hv hd hl hne hU hr hf hw.1 hL hγ hm
  exact select hd (positive_speed hv hd hl ha) hf (T := T) (F := F)
    (R := R) (ε := ε) (r := r) hw hI hresp ht he hs

lemma Selected.control_data {H₀ : ℕ → ℝ} {s₀ : ℕ → ℕ}
    (h : Selected d D U p a B M w₀ J I u P₀)
    (hv : Calibrated v) (hd : Geometry d) (hl : Label d D)
    (hs : StrictMono s₀) (hh : p.H = H₀ ∘ s₀)
    (hf : PulseFamily d D U γ ρ Y p) (ha : AlphaRange v d D a)
    (hw : WiderClasses v d D w₀ (meanMap p d u) P₀ I) :
    ControlData v d D U H₀ p.L ρ Y a (s₀ ∘ J) I := by
  refine ⟨hs.comp h.mono,ha,w₀,_,P₀,by rw [h.scales,hh]; rfl,
    injection hd (positive_speed hv hd hl ha) hf h.cont h.box h.diagram,
    fun z => ?_,h.count,h.diagram,h.isolated,hw⟩
  exact ⟨(hf.2.2.1 _ (h.box z)).2.2.2,(hf.2.2.1 _ (h.box z)).2.2.1⟩

end Corner.Prescription
