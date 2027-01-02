module
public import Resonant.PulseIter.Step
public import Resonant.PulseSum.Remainder

@[expose] public noncomputable section
namespace Corner.PulseIter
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

def path (P Q : ι → Field N) (X : Field N → Family N) : Batch ι N :=
  fun e t => X (P e + t • Q e)

def series (T : Collar d) (K : Set (E N)) (U : Family N) (χ θ : Line)
    (δ : ℕ → ℝ) (f : Batch ι N) :=
  PulseSum.assemble θ δ (approx d U (feed T K χ f))

def correction (T : Collar d) (K : Set (E N)) (U : Family N) (χ θ : Line)
    (δ : ℕ → ℝ) (p : Field N) :=
  series T K U χ θ δ (fun _ : Unit => fun _ => fixed p) () 0

lemma approx_natural {κ : Type} {H : Batch κ N} {e' : κ}
    (d : Data N) (U : Family N) (he : G e t = H e' s) (n : ℕ) :
    approx d U G n e t = approx d U H n e' s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext
    simp only [approx,update,lap,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,PulseBatch.lift,he,ih]

lemma path_eq (T : Collar d) (K : Set (E N)) (U : Family N) (χ θ : Line)
    (δ : ℕ → ℝ) (P Q : ι → Field N) :
    path P Q (correction T K U χ θ δ) = series T K U χ θ δ (affine P Q) := by
  ext e t h x
  let R : Batch Unit N := fun _ _ => fixed (P e + t • Q e)
  have he : feed T K χ R () 0 = feed T K χ (affine P Q) e t := rfl
  have hh := approx_natural d U he
  change series T K U χ θ δ R () 0 h x = _
  simp only [series,PulseSum.assemble,PulseSum.terms,PulseSum.term,Pi.mul_apply,
    Pi.sub_apply,PulseBatch.lift,hh]

lemma series_off (hz : Zone T K) (hχ : Gate χ 2 3) (U : Family N) (θ : Line)
    (δ : ℕ → ℝ) (f : Batch ι N) : Vanish (gap T K) (series T K U χ θ δ f) := by
  have hv := approx_off (feed_off T K hχ f) (gap_open hz) d U
  intro e t h x hx
  have he (i : ℕ) := hv i e t h x hx
  simp [series,PulseSum.assemble,PulseSum.terms,PulseSum.term,he]

structure Solved (T : Collar d) (K : Set (E N)) (U : Family N) (χ : Line)
    (P Q : ι → Field N) (X : Field N → Family N) : Prop where
  control : Fast K T.ρ 3 (path P Q X)
  vanish : Vanish (gap T K) (path P Q X)
  accuracy : ∀ a, Fast K T.ρ a
    (path P Q X - update d U (feed T K χ (affine P Q)) (path P Q X))

lemma Scheme.solve (hs : Scheme T K U χ) (hp : Increments d K P)
    (hq : Increments d K Q) : ∃ X, Solved T K U χ P Q X := by
  let G := feed T K χ (affine P Q)
  have hG : Fast K T.ρ 0 G := feed_bound hs.geom hs.zone hp hq hs.gate
  have hf : PulseSum.Differences K T.ρ (approx d U G) := hs.increments hG
  obtain ⟨θ,δ,hc⟩ := PulseSum.select hf
  let f := series T K U χ θ δ (affine P Q)
  have he (n : ℕ) : Fast K T.ρ ((n:ℝ)+3) (f - approx d U G n) := hc.remainder hf n
  have h₀ := he 0
  rw [show approx d U G 0 = 0 from rfl,sub_zero,Nat.cast_zero,zero_add] at h₀
  refine ⟨correction T K U χ θ δ,?_⟩
  constructor
  · rw [path_eq]
    exact h₀
  · rw [path_eq]
    exact series_off hs.zone hs.gate _ _ _ _
  intro a
  rw [path_eq]
  obtain ⟨n,hn⟩ := exists_nat_gt a
  have hu := (hs.gain G h₀ (hs.control hG n) (he n)).neg
  rw [neg_sub] at hu
  change Fast K T.ρ a (f - update d U G f)
  rw [← sub_add_sub_cancel _ (approx d U G (n+1))]
  exact ((he (n+1)).lower (by push_cast; linarith)).add (hu.lower (by linarith))


end Corner.PulseIter
