module
public import Resonant.PulseTrace.Add

@[expose] public noncomputable section
namespace Corner.PulseTrace
open Set Filter Topology Metric
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
open RefBuild PulseScale
variable {N n i j k l : ℕ} {ι : Type} {K O S : Set (E N)} {x y : E N}
  {ρ p q : Field N} {a b c h r s t A B C : ℝ} {o : Option (Fin N)}
  {u v : Family N}
open PulseBatch
variable {f g w z : Batch ι N} {α : PulseBatch.Letter N} {e : ι}
open Outside Physical
variable {d : Data N} {T : Collar d} {P Q : ι → Field N} {D : Set (E N)}
  {m : ℕ} {U V : Family N} {χ : Line}
open PulseFlat Annulus
variable {p₀ : Pulses N} {γ : ℝ} {Y : Set (Field N)} {u₀ u₁ : Controls}
variable {J : Set (ℝ × E N)} {L : Layout d} {W : Coeff N} {ν : Normal} {η : Line}
open PulseIter
variable {G F : Batch ι N}
variable {X : Field N → Family N} {θ : Line} {δ : ℕ → ℝ}
open PulseEntry
variable {A₁ : ℝ → Field N} {f₁ : Line} {M : Field N → ℝ}
  {b₀ : Piece ν d D L W η K P Q U X}
open PulseTrace
open NormalODE

def Joint (d : Data N) (F : ℝ → Field N) :=
  ∀ t, ∀ y ∈ d.surface, ContDiffAt ℝ ∞ (Function.uncurry F) (t,y)

def component (d : Data N) (v : Fin k → E N) (F : ℝ → Field N) (t : ℝ) (y : E N) :=
  NormalODE.frame d (F t) k y v

lemma Joint.swap (hf : Joint d A₁) (t : ℝ) (hy : y ∈ d.surface) :
    ContDiffAt ℝ ∞ (fun z : E N × ℝ => A₁ z.2 z.1) (y,t) :=
  (hf t _ hy).comp (f := fun z : E N × ℝ => (z.2,z.1)) (y,t)
    (contDiffAt_snd.prodMk contDiffAt_fst)

lemma Joint.read (hf : Joint d A₁) (hd : Geometry d) (v : Fin k → E N) (hy : y ∈ d.surface) :
    ContDiffAt ℝ ∞ (Function.uncurry (component d v A₁)) (0,y) :=
  (entry_inf v (Zoom.normal_inf hd hy) (hf.swap 0 hy)).comp
    (f := fun z : ℝ × E N => (z.2,z.1)) (0,y) (contDiffAt_snd.prodMk contDiffAt_fst)

lemma Joint.speed (hf : Joint d A₁) (hd : Geometry d) (v : Fin k → E N) (hy : y ∈ d.surface) :
    FirstTrace.speed (component d v A₁) y = cov d (FirstTrace.speed A₁) k y v := by
  have hn := Zoom.normal_inf hd hy
  have hs := FirstTrace.speed_smooth (r := ∞) ((hf 0 y hy).of_le (by simp))
  rw [frame_cov _ (hn.of_le (by simp)) (hs.of_le (by simp))]
  exact entry_diff v (1:ℝ) (hn.of_le (by simp)) ((hf.swap 0 hy).of_le (by simp))

lemma Joint.projected (hf : Joint d A₁) (hd : Geometry d) (v : Fin k → E N) :
    UniformFirst d.surface (fun t y => cov d (A₁ t) k y v)
      (fun y => cov d (FirstTrace.speed A₁) k y v) := by
  have h₀ := FirstTrace.one (f := component d v A₁) hd.surface_compact
    (fun y hy => (hf.read hd v hy).of_le (by simp))
  have he (t) (y) (hy : y ∈ d.surface) : cov d (A₁ t) k y v = component d v A₁ t y :=
    frame_cov _ ((Zoom.normal_inf hd hy).of_le (by simp))
      ((FirstTrace.section_smooth (hf t y hy)).of_le (by simp))
  apply Directional.of_remainder
  intro ε hε
  filter_upwards [h₀.2 ε hε] with t ht y hy
  rw [he _ _ hy,he _ _ hy,← hf.speed hd _ hy]
  exact ht y hy

lemma Joint.variation (hf : Joint d A₁) (hd : Geometry d) :
    FieldVariation d d.surface A₁ (FirstTrace.speed A₁) := by
  refine ⟨fun _ hy => FirstTrace.speed_smooth ((hf 0 _ hy).of_le (by simp)),
    FirstTrace.one hd.surface_compact (fun _ hy => (hf 0 _ hy).of_le (by simp)),
    Eventually.of_forall (fun t _ hy => FirstTrace.section_smooth (hf t _ hy)),?_,?_⟩
  · intro k
    apply Directional.of_remainder
    intro ε hε
    have hu := FirstTrace.one (f := FirstTrace.jet A₁ k) hd.surface_compact
      (fun _ hy => (FirstTrace.smooth k (hf 0 _ hy)).of_le (by simp))
    filter_upwards [hu.2 ε hε] with t ht y hy
    have he := ht y hy
    rw [FirstTrace.exchange (hf 0 _ hy)] at he
    exact he
  intro _ k
  apply Directional.of_remainder
  intro ε hε
  have hb (I : Fin k → Fin N) := (hf.projected hd (fun i => standard (I i))).2 ε hε
  filter_upwards [eventually_all.mpr hb] with t ht z hz
  exact ht z.2 z.1 hz.1


end Corner.PulseTrace
