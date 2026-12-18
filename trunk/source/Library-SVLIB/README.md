ANTLR Parser Generator for Java
=============================

ANTLR is a Parser Generator for Java.
In this Project, it was used to generate an SV-LIB Parser, including a Listener needed for further building a Boogie AST from the generated SV-LIB ParseTree.

Copyright Notice, License, and Disclaimer
-----------------------------------------

See Antlr_license.txt

Contents
-----------------------------------------

`SV-LIB.g4`: The grammar file for the SV-LIB Parser. As explained above.

`SVLibLocation.java`: A simple class to represent a location in an SV-LIB file.

`ParseTreeElementWrapper.java`: A simple wrapper class for ParseTree objects to be used in Ultimate, wrapped as an IElement. It also contains the filename.
