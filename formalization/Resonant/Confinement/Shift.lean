module
public import Resonant.Orientation.Stable

@[expose] public noncomputable section
namespace Corner.Confinement
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Quartic Doublet
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P : Problem S} {R : Resolution P}
  {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling} {p : PhaseFamily}
  {k i j n m : ℕ} {a b c h s t C K r ε : ℝ} {σ τ : Bool}
  {u w f g e d ξ ζ : Wave} {α β γ μ : ℂ} {Y Z : H}
  {d₁ : Data 2} {D : Set (E 2)}
open Compass
variable {δ ρ : ℝ}
open Corner.Orientation Passage
variable {η κ : ℝ} {G : Strip.Axis → Wave}


lemma move (H : Cluster R M h a r K i j) (hb : |b-a| ≤ r/2) :
    Cluster R M h b (r/2) (K+1) i j := by
  refine ⟨H.lower,half_pos H.pos,by linarith [H.short],by linarith [H.bound],
    by linarith [H.shift,H.short,abs_le.mp hb],fun k hk => H.outer k ?_⟩
  linarith only [abs_sub_le (R.val k) b a,hk,hb]

lemma locate (H : Cluster R M h a r K i j) (hp : Corner.Duo.Pair M h P.T a b ε)
    (ht : 0 < t) (hs : t < r)
    (he : 16 * ε^2 * (1+K) < t^2 * b) :
    |R.val i - a| ≤ t ∧ |R.val j - a| ≤ t := by
  obtain ⟨l,k,hlk,hl,hk⟩ := hp.two R H.lower ht (hs.le.trans H.short) H.bound H.shift he
  rcases H.outer l (hl.trans_lt hs) with rfl|rfl <;>
    rcases H.outer k (hk.trans_lt hs) with h'|h'
  · exact (hlk h'.symm).elim
  · rwa [← h',and_iff_right hl]
  · rwa [← h',and_iff_left hl]
  exact (hlk h'.symm).elim

lemma read (H : BandAt v M S L c C h) (R : Resolution ((H.valid.bound S).problem 0))
    (n : ℕ) (σ : Bool) : L h n 0 σ = R.val (ix n σ) :=
  OpTime.read_level H.scale (H.valid.bound S) R (by
    rw [ix,Nat.sub_add_cancel (Azimuth.index_pos ..)]
    exact H.labels n 0 σ)

lemma separate (H : BandAt v M S L c C h) (hn : NearEnergy v M L c h n 0)
    (ha : |a-waveCompare v M h n 0| ≤ h*speed v M/2)
    (hp : Corner.Duo.Pair M h ((H.valid.bound S).problem 0).T a b ε)
    (ht : 0 < t) (hs : t < h*speed v M/2)
    (he : 16 * ε^2 * (1+(cap S c+1)) < t^2 * b) :
    |L h n 0 true - L h n 0 false| ≤ 2*t := by
  obtain ⟨R⟩ := resolve ((H.valid.bound S).problem 0)
  obtain ⟨hl,hr⟩ := locate (move (H.cluster hn R) ha) hp ht hs he
  rw [read H R n true,read H R n false]
  exact (abs_sub_le _ a _).trans (by rw [abs_sub_comm a]; linarith)


end Corner.Confinement
