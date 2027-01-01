module
public import Resonant.PulseEntry.Stationary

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

lemma Piece.jet_germ (b₀ : Piece ν d D L W η K P Q U X)
    (hh : 0 < h) (hr : Real.sqrt h < d.r₀) (hs : |h*s| ≤ Real.sqrt h)
    (hy : y ∈ d.surface) (e : ι) (t : ℝ) (l : ℕ) :
    jet (datum d P Q e t) (central L.T W) (path P Q (trial U X) e t) l =ᶠ[𝓝 (h,y,s)]
      jet d (central L.T W) U l := by
  have ht := hs.trans_lt (hr.trans L.T.radius)
  have hm : place d .fast (h,y,s) ∈ core L.T :=
    small_core hh (atR_mem b₀.geom hy ht) (by
      change |L.T.ρ (d.atR y (h*s))| ≤ Real.sqrt h
      rw [(L.T.inverse _ hy _ ht).1]; exact hs)
  filter_upwards [(place_reg b₀.geom hy h s .fast).continuousAt.eventually
    ((core_open L.T).eventually_mem hm)] with ⟨a,z,r⟩ hz
  have he : X (P e + t • Q e) a (d.atR z (a*r)) = 0 :=
    b₀.vanish e t a _ (Or.inr hz)
  simp only [jet,jetError,Corner.Z,datum,Data.mean,path,trial,fixed,Pi.add_apply,Data.atR,
    Data.normal,Data.κ] at he ⊢
  rw [he]
  ring

lemma Piece.jet_bound (b₀ : Piece ν d D L W η K P Q U X) (l i j k : ℕ) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e, ∀ y ∈ d.surface, ∀ s, |h*s| ≤ Real.sqrt h →
      LineField d d.surface (fun t => readJet (datum d P Q e t) (central L.T W)
        (path P Q (trial U X) e t) l i k h s)
        (fun p => covNorm d p j y) (C*h^(l+1)*(Real.sqrt (1+s^2))^(l+2)) := by
  have hu := b₀.prep.pre
  have hw := b₀.prep.tube
  obtain ⟨C,hC,hb⟩ := (hu.expansion b₀.geom b₀.label hw).2.2.2 l i j k
  refine ⟨C,hC,?_⟩
  filter_upwards [short b₀.geom,small,hw.jet_reg b₀.geom hu.smooth l,hb]
    with h hr hh ht hb e y hy s hs
  have hv : valid d .fast h s := ⟨hs.trans hr.le,trivial⟩
  have hp : Smooth d.surface (readJet d (central L.T W) U l i k h s) :=
    fun z hz => section_smooth (fastAt_smooth (logAt_smooth (ht z hz s hv) i) k)
  exact stationary_bound hp (fun t z hz => read_germ (b₀.jet_germ hh.1 hr hs hz e t l) i k)
    hy (hb y hy s hs)

lemma Piece.expansion (b₀ : Piece ν d D L W η K P Q U X) (e : ι) :
    Expansion ν (datum d P Q e 0) D (path P Q (trial U X) e 0) (central L.T W) := by
  have hu := b₀.prep.pre.expansion b₀.geom b₀.label b₀.prep.tube
  refine ⟨hu.1,hu.2.1,hu.2.2.1,fun l i j k => ?_⟩
  obtain ⟨C,hC,hb⟩ := b₀.jet_bound l i j k
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with h hb y hy s hs
  rw [datum,Prescription.covNorm_mean]
  exact (hb e y hy s hs).2.1


end Corner.PulseEntry
