module
public import Resonant.PulseIter.Global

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

def trial (U : Family N) (X : Field N → Family N) (p : Field N) :=
  U + (fixed p + X p)

def datum (d : Data N) (P Q : ι → Field N) (e : ι) (t : ℝ) :=
  d.mean (d.p + (P e + t • Q e))

def error (d : Data N) (U : Family N) (P Q : ι → Field N) (X : Field N → Family N) :
    Batch ι N := fun e t => Corner.residual (datum d P Q e t) (path P Q (trial U X) e t)

lemma cancellation (hd : Geometry d) (hz : Zone T K) (hG : Vanish (gap T K) G)
    (hf : Vanish (gap T K) f) (hh : 0 < h) (e : ι) (t : ℝ) (x : E N) :
    denom d h x * (f e t h x - update d U G f e t h x) =
      -(h^3) * (G e t h x + Lap (f e t h) x) +
        (2*(U h x-d.p x)+f e t h x)*f e t h x := by
  change denom d h x * (f e t h x - (denom d h x)⁻¹ *
    (h^3 * (G e t h x + Lap (f e t h) x) - defect d U h x * f e t h x -
      f e t h x * f e t h x)) = _
  by_cases hx : x ∈ K
  · rw [mul_sub,← mul_assoc (denom d h x),mul_inv_cancel₀ (hz.denom_pos hd hh hx).ne',
      show 2 * (U h x - d.p x) = denom d h x + defect d U h x from
        congrFun (congrFun (linear_part d U).symm h) x]
    ring
  have he : (h,x) ∈ gap T K := Or.inl ⟨trivial,hx⟩
  have hl : Lap (f e t h) x = 0 := hf.lap (gap_open hz) e t h x he
  simp [hl,hf e t h x he,hG e t h x he]

def numerator (d : Data N) (U : Family N) (G R f : Batch ι N) :=
  PulseBatch.lift (denom d) * (f - update d U G f) -
    PulseBatch.lift (cubeH N) * (lap R - G)

lemma exact_residual (hd : Geometry d) (hz : Zone T K) (hG : Vanish (gap T K) G)
    (hf : Vanish (gap T K) (path P Q X)) (hh : 0 < h)
    (hu : ContDiffAt ℝ 2 (U h) x) (hr : ContDiffAt ℝ 2 (P e + t • Q e) x)
    (hv : ContDiffAt ℝ 2 (path P Q X e t h) x) :
    Corner.residual d U h x +
      numerator d U G (affine P Q) (path P Q X) e t h x / h^2 =
    error d U P Q X e t h x := by
  let W := path P Q X e t h
  let R := P e + t • Q e
  have hl : Lap (U h + (R + W)) x = Lap (U h) x + (Lap R x + Lap W x) :=
    (hu.laplacian_add (hr.add hv)).trans (congrArg (Lap (U h) x + ·) (hr.laplacian_add hv))
  change Corner.residual d U h x +
    (denom d h x * (W x - update d U G (path P Q X) e t h x) -
      h^3 * (Lap R x - G e t h x)) / h^2 =
    Corner.F (d.mean (d.p + R)) h (U h + (R + W)) x / h^2
  rw [show denom d h x * (W x - update d U G (path P Q X) e t h x) = _ from
    cancellation hd hz hG hf hh e t x,Corner.residual,← add_div]
  simp only [Corner.F,hl,Data.mean,Pi.add_apply,W]
  ring


end Corner.PulseIter
