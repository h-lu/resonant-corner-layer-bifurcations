module
public import Resonant.FibreBase.Modes
public import Resonant.LogMask.Localized

@[expose] public noncomputable section
namespace Corner.FibrePull
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming)
open FibreBase Mixed
open Rotation (ray section_eq)
open FibreGauge (gain gain_smooth)
variable {d : Data N} {d' : Data m} {Φ : E m → E N}
  {T : ι → Field (k+1+j)} {Z₀ : ι → Field (k+1)}
  {A : Base (k+1)} {b₀ : Bool}

lemma along_set (hd : Geometry d) (hs : ∀ᶠ i in R.l, Smooth d.closed (F i))
    (hb : ∀ k, Spatial R b₀ d k F)
    (hx : ∀ᶠ i in (onSet R d'.closed).l, Φ i.2 ∈ d.closed) (n : ℕ) :
    Mixed.Path (onSet R d'.closed) (fun i => Φ i.2) b₀ n (fun i => F i.1) := by
  apply Run.of_iterated (((on_fst _ _).eventually hs).and hx |>.mono fun _ h => h.1 _ h.2)
  intro k _
  obtain ⟨A,ha,he⟩ := hb k
  have hn : Cost R b₀ A := by
    apply Cost.of_le ha
    obtain ⟨x,hx⟩ := hd.2.2.2.2.1
    filter_upwards [he] with i hi
    have ha' := hi x hx.1
    rw [Real.norm_eq_abs,abs_of_nonneg ((norm_nonneg _).trans ha')]
  apply Cost.of_le (RankOne.pull hn (S := onSet R d'.closed) (on_fst _ _) (fun _ => rfl))
  filter_upwards [(on_fst _ _).eventually he,hx] with i hi hv
  exact (hi _ hv).trans (le_abs_self _)

lemma poly (hd : Geometry d) (he : Geometry d') (hs : ∀ᶠ i in R.l, Smooth d.closed (F i))
    (hb : ∀ k, Spatial R false d k F) (hΦ : ∀ y ∈ d'.closed, ContDiffAt ℝ ∞ Φ y)
    (hm : MapsTo Φ d'.closed d.closed) (n : ℕ) :
    Spatial R false d' n (fun i => F i ∘ Φ) := by
  have hx := on_mem R d'.closed
  have hc := JetPull.chain (along_set hd hs hb (hx.mono fun _ hi => hm hi) n)
    (JetPull.compact he.compact hΦ hx n)
  have hf := hc.iterated n le_rfl
  obtain ⟨C,hC,b,he⟩ := (show Variation.Growth _ _ _ from hf)
  exact ⟨_,Variation.Growth.power R.scale hC b,(on_iff.mp he).mono fun _ hi x hx => (hi x hx).2⟩

end Corner.FibrePull
