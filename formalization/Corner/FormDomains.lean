module
public import Corner.Transfer

/-! Form-domain meaning of the meridian test equations and Fourier packets.
The unnormalized product measure is used only for almost-everywhere
agreement and L² membership. Every pairing uses the normalized circle. -/
@[expose] public noncomputable section
namespace Corner
open Set Filter MeasureTheory Topology
open scoped ContDiff Classical InnerProductSpace
set_option autoImplicit false
variable {r k : ℕ}

def meridianMeasure : Measure (ℝ × ℝ) :=
  (volume : Measure ℝ).prod (volume.restrict (Ico 0 period))

def WaveL2 (u : Wave) := MemLp (Function.uncurry u) 2 meridianMeasure
def WaveEqual (u w : Wave) := Function.uncurry u =ᵐ[meridianMeasure] Function.uncurry w
def WaveJet.same (u w : WaveJet) :=
  WaveEqual u.val w.val ∧ WaveEqual u.z w.z ∧ WaveEqual u.x w.x

def confine (u : Wave) : Wave := fun z x => (Real.sqrt (1+|z|) : ℂ) * u z x

/-- Distributional derivatives, including the periodic seam in x. The
normal potential imposes precisely the additional |z|-weighted integral. -/
def WaveDomain (u : WaveJet) :=
  WaveL2 u.val ∧ WaveL2 u.z ∧ WaveL2 u.x ∧ WaveL2 (confine u.val) ∧
  ∀ w, rapidWave w →
    bracket (dz w) u.val + bracket w u.z = 0 ∧
    bracket (dx w) u.val + bracket w u.x = 0

def jetDistSq (u w : WaveJet) :=
  waveNorm (u.z-w.z)^2 + waveNorm (u.x-w.x)^2 + waveNorm (confine (u.val-w.val))^2

def zeroJet : WaveJet := ⟨0,0,0⟩

def MeridianCore :=
  (∀ w, rapidWave w → WaveDomain (waveJet w)) ∧
  (∀ u, WaveDomain u → ∀ ε > (0 : ℝ), ∃ w, rapidWave w ∧ jetDistSq u (waveJet w) < ε^2) ∧
  (∀ u : ℕ → WaveJet, (∀ i, WaveDomain (u i) ∧ jetDistSq (u i) zeroJet ≤ 1) →
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ w, WaveL2 w ∧
      Tendsto (fun i => waveNorm ((u (σ i)).val - w)) atTop (𝓝 0))

def FormMode (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (l : ℝ) (u : WaveJet) :=
  WaveDomain u ∧ bracket u.val u.val = 1 ∧
  ∀ w, WaveDomain w → jetForm v M h m w u = (l : ℂ)*bracket w.val u.val

def FormSolve (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) (f : Wave) (u : WaveJet) :=
  WaveDomain u ∧ ∀ w, WaveDomain w → jetForm v M h m w u = bracket w.val f

/-- An orthonormal basis dense in complex L². Index 0 here corresponds
to ordered index 1. The resolvent is tested against the whole form domain. -/
def MeridianSpectrum (v : Normal) (M : Cylinder) (h : ℝ) (m : ℕ) :=
  (∃ l : ℕ → ℝ, ∃ e : ℕ → Wave, Monotone l ∧ Tendsto l atTop atTop ∧
    (∀ i, CMode v M h m (l i) (e i) ∧ COrdered v M h m (i+1) (l i)) ∧
    (∀ i j, i ≠ j → bracket (e i) (e j) = 0) ∧
    ∀ f, WaveL2 f → ∀ ε > (0 : ℝ), ∃ n : ℕ, ∃ a : Fin n → ℂ,
      waveNorm (f - ∑ i, a i • e i.val) < ε) ∧
  (∀ l u, CMode v M h m l u → FormMode v M h m l (waveJet u)) ∧
  (∀ l u, FormMode v M h m l u → ∃ w, CMode v M h m l w ∧ u.same (waveJet w)) ∧
  ((¬ ∃ w, CMode v M h m 0 w) → ∀ f, rapidWave f →
    ∃ u, CInverse v M h m f u ∧ FormSolve v M h m f (waveJet u) ∧
      (∀ w, CInverse v M h m f w → w = u) ∧
      ∀ w, FormSolve v M h m f w → w.same (waveJet u))

/-- The lower bound is uniform in the angular degree, for this h. -/
def CylinderSpectrum (v : Normal) (M : Cylinder) (h : ℝ) :=
  (∀ m, MeridianSpectrum v M h m) ∧
  ∃ C > (0 : ℝ), ∀ (m : ℕ) l u, CMode v M h m l u → (h*m)^2 - C ≤ l

/-- The real direct sum in Fourier coordinates. All integer degrees are
allowed in the completion. The reality condition is equality almost everywhere. -/
abbrev FormPacket (r : ℕ) := Fin r → ℤ → WaveJet

def packetJet (u : Packet r) : FormPacket r := fun i m => waveJet (u i m)

def realDomain (M : Fin r → Cylinder) (u : FormPacket r) :=
  ∀ i, (∀ m, WaveDomain (u i m) ∧ WaveEqual (u i (-m)).val (conjugateWave (u i m).val) ∧
    ((M i).toroidal = false → m ≠ 0 → WaveEqual (u i m).val 0)) ∧
    Summable (fun m : ℤ => jetDistSq (u i m) zeroJet + (m : ℝ)^2 * waveNorm (u i m).val^2)

def packetDistanceSq (u w : FormPacket r) :=
  ∑ i, ∑' m : ℤ, (jetDistSq (u i m) (w i m) + (m : ℝ)^2 * waveNorm ((u i m).val-(w i m).val)^2)

def SamePacket (u w : FormPacket r) := ∀ i m, (u i m).same (w i m)

def fullPair (u w : FormPacket r) :=
  ∑ i, (∑' m : ℤ, bracket (u i m).val (w i m).val).re

def fullForm (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (u w : FormPacket r) :=
  ∑ i, (∑' m : ℤ, jetForm v (M i) h m.natAbs (u i m) (w i m)).re

def FullMode (v : Normal) (M : Fin r → Cylinder) (h l : ℝ) (u : FormPacket r) :=
  realDomain M u ∧ fullPair u u = 1 ∧
    ∀ w, realDomain M w → fullForm v M h w u = l*fullPair w u

def FullInverseSquare (v : Normal) (M : Fin r → Cylinder) (h : ℝ)
    (e : Fin k → Packet r) (x : E k) (u : FormPacket r) :=
  let orth := fun w => realDomain M w ∧ ∀ i, fullPair (packetJet (e i)) w = 0
  orth u ∧ ∀ w, orth w →
    fullForm v M h w u = fullPair w (packetJet (packetSquare M h (packetSum e x)))

/-- Finite support is a conclusion for spectral vectors of bounded level.
A general element of the form domain only has summable energy. -/
def PacketCore (v : Normal) (M : Fin r → Cylinder) (h : ℝ) :=
  (∀ u, RealPacket M u → realDomain M (packetJet u) ∧ RealPacket M (packetSquare M h u) ∧
    ∀ i z x φ, evaluatePacket (packetSquare M h u) i z x φ =
      multiplier (M i) h z x * (evaluatePacket u i z x φ)^2) ∧
  (∀ u, realDomain M u → ∀ ε > (0 : ℝ), ∃ w, RealPacket M w ∧
    packetDistanceSq u (packetJet w) < ε^2) ∧
  (∀ u w, realDomain M u → realDomain M w → ∀ i,
    Summable (fun m : ℤ => bracket (u i m).val (w i m).val) ∧
    Summable (fun m : ℤ => jetForm v (M i) h m.natAbs (u i m) (w i m))) ∧
  (∀ l u, MMode v M h l u → FullMode v M h l (packetJet u)) ∧
  (∀ R : ℝ, ∃ J : ℕ, ∀ l ≤ R, ∀ u, FullMode v M h l u →
    ∃ w, MMode v M h l w ∧ SamePacket u (packetJet w) ∧
      ∀ i m, J < m.natAbs → w i m = 0) ∧
  ∀ (k : ℕ) (e : Fin k → Packet r) (S : Set ℝ), MFrame v M h S e →
    (∀ w, MMode v M h 0 w → 0 ∈ S) → ∀ x,
    ∃ Y, ModelInverseSquare v M h e x Y ∧ FullInverseSquare v M h e x (packetJet Y) ∧
      (∀ w, ModelInverseSquare v M h e x w → w = Y) ∧
      ∀ w, FullInverseSquare v M h e x w → SamePacket w (packetJet Y)

end Corner
