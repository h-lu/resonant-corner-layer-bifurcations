module
public import Resonant.PulseEntry.Wall

@[expose] public noncomputable section
namespace Corner.PulseEntry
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

lemma Piece.composite (b₀ : Piece ν d D L W η K P Q U X) (hv : Calibrated ν)
    (hk : K ⊆ d.strip) (e : ι) :
    Composite ν (datum d P Q e 0) D (path P Q (trial U X) e 0) η L.χb L.b := by
  have hu := b₀.prep.composite
  refine ⟨hu.1,hu.2.1,hu.2.2.1,fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · obtain ⟨C,hC,hb⟩ := b₀.inner_bound hv i j
    refine ⟨C,hC,?_⟩
    filter_upwards [hb] with h hh y hy r hr
    rw [datum,Prescription.covNorm_mean]
    exact (hh e y hy r hr).2.1
  · obtain ⟨C,hC,hb⟩ := b₀.wall_bound hk i
    exact ⟨C,hC,hb.mono fun _ hh _ hx _ hy _ hs => (hh e _ hx _ hy _ hs).1⟩
  obtain ⟨C,hC,hb⟩ := b₀.outer_bound hk i
  exact ⟨C,hC,hb.mono fun _ hh _ hx hy => (hh e _ hx hy).1⟩

lemma Piece.reference (b₀ : Piece ν d D L W η K P Q U X) (hv : Calibrated ν)
    (hk : K ⊆ d.strip) (e : ι) :
    Reference ν (datum d P Q e 0) D (path P Q (trial U X) e 0) := by
  exact ⟨b₀.regular.mono fun _ hh => hh e 0,b₀.flat e,b₀.weights e,
    ⟨central L.T W,b₀.expansion e⟩,η,L.χb,L.b,b₀.composite hv hk e⟩


end Corner.PulseEntry
