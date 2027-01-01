module
public import Resonant.OrbitJet.Fibre
public import Resonant.JetPull.Chain
public import Resonant.Locality.Interpolate

@[expose] public noncomputable section
namespace Corner.OrbitJet
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Outside Zoom Locality Flatten
variable {N i j k n : ℕ} {x y z : E N} {d : Data N} {D : Set (E N)}
  {f p : Field N} {U V : Family N} {W : Coeff N} {v : Normal}
  {a b c h t s r K : ℝ} {g : E N ≃ₗᵢ[ℝ] E N}
  {ι : Type} {l : Filter ι} {τ : ι → ℝ} {X : ι → E N}
open Away Folds Mixed
variable {B : Base N} {R : Regime ι} {Y : ι → Field N} {b₀ : Bool}
  {Φ : E N → E N}

lemma along (hs : ∀ᶠ i in R.l, Smooth d.closed (Y i))
    (hb : ∀ k, Spatial R b₀ d k Y) (hx : ∀ᶠ i in R.l, X i ∈ d.closed) (n : ℕ) :
    Mixed.Path R X b₀ n Y := by
  apply Run.of_iterated ((hs.and hx).mono fun _ h => h.1 _ h.2)
  intro k _
  obtain ⟨A,ha,he⟩ := hb k
  exact Cost.of_le ha ((he.and hx).mono fun _ h => h.1 _ h.2)

lemma along_set (hd : Geometry d) (hs : ∀ᶠ i in R.l, Smooth d.closed (Y i))
    (hb : ∀ k, Spatial R b₀ d k Y)
    (hx : ∀ᶠ i in (onSet R d.closed).l, Φ i.2 ∈ d.closed) (n : ℕ) :
    Mixed.Path (onSet R d.closed) (fun i => Φ i.2) b₀ n (fun i => Y i.1) := by
  apply Run.of_iterated (((on_fst _ _).eventually hs).and hx |>.mono fun _ h => h.1 _ h.2)
  intro k _
  obtain ⟨A,ha,he⟩ := hb k
  have hn : Cost R b₀ A := by
    apply Cost.of_le ha
    obtain ⟨x,hx⟩ := hd.2.2.2.2.1
    filter_upwards [he] with i hi
    have ha' := hi x hx.1
    rw [Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans ha')]
  apply Cost.of_le (RankOne.pull hn (S := onSet R d.closed) (on_fst _ _) (fun _ => rfl))
  filter_upwards [(on_fst _ _).eventually he,hx] with i hi hv
  exact (hi _ hv).trans (le_abs_self _)

lemma poly (hd : Geometry d) (hs : ∀ᶠ i in R.l, Smooth d.closed (Y i))
    (hb : ∀ k, Spatial R false d k Y) (hΦ : ∀ y ∈ d.closed, ContDiffAt ℝ ∞ Φ y)
    (hm : MapsTo Φ d.closed d.closed) (n : ℕ) :
    Spatial R false d n (fun i => Y i - Y i ∘ Φ) := by
  have hx := on_mem R d.closed
  have ht := along_set (Φ := id) hd hs hb hx n
  have hc := JetPull.chain (along_set hd hs hb (hx.mono fun _ hi => hm hi) n)
    (JetPull.compact hd.compact hΦ hx n)
  have hf := (ht.sub hc).iterated n le_rfl
  obtain ⟨C,hC,b,he⟩ := (show Variation.Growth _ _ _ from hf)
  exact ⟨_,Variation.Growth.power R.scale hC b,(on_iff.mp he).mono fun _ hi x hx => (hi x hx).2⟩

lemma reference (B : Base N) (h : Reference v B.d D U) (R : Regime ι) (n : ℕ) :
    Spatial R false B.d n (U ∘ R.h) := by
  have hh := R.down.eventually (smoothN h.1)
  have he := hh.mono fun _ h => Away.trace_eq B h.2
  exact (Away.reference_jets (R := R) h.1 h.2.2.1 h.2.1 he n).spatial
    (hh.mono fun _ h => h.2) he

end Corner.OrbitJet
